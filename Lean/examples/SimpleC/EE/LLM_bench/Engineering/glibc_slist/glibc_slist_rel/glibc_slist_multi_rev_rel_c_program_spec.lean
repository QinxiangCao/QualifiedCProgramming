import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec
import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_free_rel_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program
open MonadLib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance glibc_slist_multi_rev_rel_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.glibc_slist_clean_multi_rev.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL X : ((List Int) -> (Unit -> Prop)),
ALL l1 : (List Int),
ALL l2 : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun ((x, y) : Int × Int) =>
  (“ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_rev_M (l1) (l2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (EX l3 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3))) F)

noncomputable def FnPtrSpec.glibc_slist_clean_multi_rev.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "glibc_slist_clean_multi_rev" ) ) (Specs.glibc_slist_clean_multi_rev.low_level_spec (programVariables := programVariables))

noncomputable def Specs.glibc_slist_clean_multi_rev.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l1 : (List Int),
ALL l2 : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun ((x, y) : Int × Int) =>
  (( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval ((l2).reverse ++ (l1).reverse)))) F)

noncomputable def FnPtrSpec.glibc_slist_clean_multi_rev.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "glibc_slist_clean_multi_rev" ) ) (Specs.glibc_slist_clean_multi_rev.high_level_spec (programVariables := programVariables))

noncomputable def Specs.rev_append_local.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL X : ((List Int) -> (Unit -> Prop)),
ALL l1 : (List Int),
ALL l2 : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun ((src, dst) : Int × Int) =>
  (“ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (rev_append_local_M (l1) (l2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l2)))
(fun ((src, dst) : Int × Int) (retval : Int) =>
  (EX l3 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3))) F)

noncomputable def FnPtrSpec.rev_append_local.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "rev_append_local" ) ) (Specs.rev_append_local.low_level_spec (programVariables := programVariables))

noncomputable def Specs.rev_append_local.low_level_spec_aux [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL B : Type,
ALL cont : ((List Int) -> ( MonadLib.MonadErr.M  Unit (B))),
ALL X : ((B) -> (Unit -> Prop)),
ALL l1 : (List Int),
ALL l2 : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun ((src, dst) : Int × Int) =>
  (“ ((@MonadLib.safeExec Unit (B)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (B)) ((rev_append_local_M (l1) (l2))) (cont)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  src l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  dst l2)))
(fun ((src, dst) : Int × Int) (retval : Int) =>
  (EX l3 : (List Int),
  “ ((@MonadLib.safeExec Unit (B)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (B)) (((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3))) (cont)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l3))) F)

noncomputable def FnPtrSpec.rev_append_local.low_level_spec_aux [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "rev_append_local" ) ) (Specs.rev_append_local.low_level_spec_aux (programVariables := programVariables))

noncomputable def Specs.list_append_raw.low_level_spec_aux [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.list_append_raw.low_level_spec_aux (programVariables := programVariables)

noncomputable def FnPtrSpec.list_append_raw.low_level_spec_aux [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "list_append_raw" ) ) (Specs.list_append_raw.low_level_spec_aux (programVariables := programVariables))

noncomputable def Specs.list_tail.low_level_spec_aux [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.list_tail.low_level_spec_aux (programVariables := programVariables)

noncomputable def FnPtrSpec.list_tail.low_level_spec_aux [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "list_tail" ) ) (Specs.list_tail.low_level_spec_aux (programVariables := programVariables))

noncomputable def Specs.glibc_slist_clean_free.low_level_spec_aux [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.glibc_slist_clean_free.low_level_spec_aux (programVariables := programVariables)

noncomputable def FnPtrSpec.glibc_slist_clean_free.low_level_spec_aux [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "glibc_slist_clean_free" ) ) (Specs.glibc_slist_clean_free.low_level_spec_aux (programVariables := programVariables))

noncomputable def Specs.free_list_node.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.free_list_node.default (programVariables := programVariables)

noncomputable def FnPtrSpec.free_list_node.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free_list_node" ) ) (Specs.free_list_node.default (programVariables := programVariables))

noncomputable def Specs.malloc_list_node.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.malloc_list_node.default (programVariables := programVariables)

noncomputable def FnPtrSpec.malloc_list_node.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc_list_node" ) ) (Specs.malloc_list_node.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_rev_rel_c_program_spec
