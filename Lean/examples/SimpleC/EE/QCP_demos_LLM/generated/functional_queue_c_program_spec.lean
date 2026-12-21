import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program
import SimpleC.EE.QCP_demos_LLM.generated.sll_def_h_program
import SimpleC.EE.QCP_demos_LLM.generated.functional_queue_def_h_program
import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.QCP_demos_LLM.functional_queue_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program
open SimpleC.EE.QCP_demos_LLM.generated.sll_def_h_program
open SimpleC.EE.QCP_demos_LLM.generated.functional_queue_def_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance functional_queue_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.dequeue.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "queue") 0))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL x : Int,
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "queue") 0))], (CT_basic (CT_int Signed I32)))
(fun (q : Int) =>
  ((store_queue q (x :: l))))
(fun (q : Int) (retval : Int) =>
  (“ (retval = x) ”
  &&  (store_queue q l))) F)

noncomputable def FnPtrSpec.dequeue.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dequeue" ) ) (Specs.dequeue.default (programVariables := programVariables))

noncomputable def Specs.enqueue.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "queue") 0)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "queue") 0)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((q, x) : Int × Int) =>
  ((store_queue q l)))
(fun ((q, x) : Int × Int) (_ : Unit) =>
  ((store_queue q (l ++ (x :: (@List.nil Int)))))) F)

noncomputable def FnPtrSpec.enqueue.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "enqueue" ) ) (Specs.enqueue.default (programVariables := programVariables))

noncomputable def Specs.pop.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL x : Int,
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0)))], (CT_basic (CT_int Signed I32)))
(fun (p : Int) =>
  (EX p_v : Int,
  ((p) # Ptr |-> (p_v))
  ** (sll p_v (x :: l))))
(fun (p : Int) (retval : Int) =>
  (EX p_v_2 : Int,
  “ (retval = x) ”
  &&  ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 l))) F)

noncomputable def FnPtrSpec.pop.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pop" ) ) (Specs.pop.default (programVariables := programVariables))

noncomputable def Specs.push.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((p, x) : Int × Int) =>
  (EX p_v : Int,
  ((p) # Ptr |-> (p_v))
  ** (sll p_v l)))
(fun ((p, x) : Int × Int) (_ : Unit) =>
  (EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 (x :: l)))) F)

noncomputable def FnPtrSpec.push.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "push" ) ) (Specs.push.default (programVariables := programVariables))

noncomputable def Specs.reverse.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun (p : Int) =>
  ((sll p l)))
(fun (p : Int) (retval : Int) =>
  ((sll retval (l).reverse))) F)

noncomputable def FnPtrSpec.reverse.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "reverse" ) ) (Specs.reverse.default (programVariables := programVariables))

noncomputable def Specs.free_list_cell.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_basic CT_void))
(fun (p : Int) =>
  (EX x : Int, EX y : Int,
  ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (x))
  ** ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (y))))
(fun (p : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free_list_cell.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free_list_cell" ) ) (Specs.free_list_cell.default (programVariables := programVariables))

noncomputable def Specs.malloc_list_cell.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : Int) =>
  (EX retval_next : Int, EX retval_data : Int,
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_next = (0 : Int)) ” &&
  “ (retval_data = (0 : Int)) ”
  &&  ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (retval_data)))) F)

noncomputable def FnPtrSpec.malloc_list_cell.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc_list_cell" ) ) (Specs.malloc_list_cell.default (programVariables := programVariables))

end SimpleC.EE.QCP_demos_LLM.generated.functional_queue_c_program_spec
