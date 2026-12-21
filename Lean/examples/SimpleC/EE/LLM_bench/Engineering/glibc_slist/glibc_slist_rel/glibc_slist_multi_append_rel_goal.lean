import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_c_program
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_c_program_spec
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_free_rel_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_c_program
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program
open MonadLib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance glibc_slist_multi_append_rel_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def glibc_slist_clean_multi_append_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_append_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (l1) (l2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_append_M (l1) (l2) (l3)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (l1) (l2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_multi_append_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_append_M (l1) (l2) (l3)) X)) ,
  ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (l1) (l2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X)

noncomputable def glibc_slist_clean_multi_append_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l3 : (List Int)) (z : Int) (retval : Int) (l3_2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3_2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  EX l4 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (l4) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l3 : (List Int)) (l3_2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3_2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (l3_2) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_multi_append_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l3 : (List Int)) (l3_2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3_2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X)) ,
  ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (l3_2) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X)

noncomputable def glibc_slist_clean_multi_append_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (l3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3)
|--
  EX l4 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l4)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l4)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3)) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_multi_append_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X)) ,
  ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3)) X)

noncomputable def glibc_slist_clean_multi_append_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (l1) (l2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (l1) (l2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (l1) (l2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)

noncomputable def glibc_slist_clean_multi_append_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l3 : (List Int)) (z : Int) (retval : Int) (l4 : (List Int)) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (l4) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (l4) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) (( SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib.list_append_raw_M  (l4) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)

noncomputable def glibc_slist_clean_multi_append_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
  (( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3))
|--
  EX X : ((List Int) -> (Unit -> Prop)),
  EX l1_2 : (List Int),
  EX l2_2 : (List Int),
  EX l3_2 : (List Int),
  (“ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_append_M (l1_2) (l2_2) (l3_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3_2))
  **
  (ALL retval : Int,
  (EX l4 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l4)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l4))
  -*
  (( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval ((l1 ++ l2) ++ l3))))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_glibc_slist_clean_multi_append_partial_solve_wit_1 : glibc_slist_clean_multi_append_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_append_partial_solve_wit_2 : glibc_slist_clean_multi_append_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_append_entail_wit_1 : glibc_slist_clean_multi_append_entail_wit_1 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_append_entail_wit_2 : glibc_slist_clean_multi_append_entail_wit_2 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_append_return_wit_1 : glibc_slist_clean_multi_append_return_wit_1 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_append_low_level_spec_entail_high_level_spec : glibc_slist_clean_multi_append_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_append_rel_goal
