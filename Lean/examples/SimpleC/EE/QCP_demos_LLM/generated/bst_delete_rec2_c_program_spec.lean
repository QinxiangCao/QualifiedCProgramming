import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program
import SimpleC.EE.QCP_demos_LLM.generated.bst_def_h_program
import SimpleC.EE.QCP_demos_LLM.bst_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program
open SimpleC.EE.QCP_demos_LLM.generated.bst_def_h_program
open SimpleC.EE.QCP_demos_LLM.Bst
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance bst_delete_rec2_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.delete.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_pointer (CT_struct (CTN_named "tree") 0))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL tr : tree,
naive_C_Rules.HoareFun ([(CT_pointer (CT_pointer (CT_struct (CTN_named "tree") 0))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((b, x) : Int × Int) =>
  (EX b_v : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr |-> (b_v))
  ** (store_tree b_v tr)))
(fun ((b, x) : Int × Int) (_ : Unit) =>
  (EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (tree_delete' (x) (tr))))) F)

noncomputable def FnPtrSpec.delete.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "delete" ) ) (Specs.delete.low_level_spec (programVariables := programVariables))

noncomputable def Specs.delete.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_pointer (CT_struct (CTN_named "tree") 0))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL m : mapping,
naive_C_Rules.HoareFun ([(CT_pointer (CT_pointer (CT_struct (CTN_named "tree") 0))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((b, x) : Int × Int) =>
  (EX b_v : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr |-> (b_v))
  ** (Bst.store_map b_v m)))
(fun ((b, x) : Int × Int) (_ : Unit) =>
  (EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (Bst.store_map b_v_2 (map_delete (x) (m))))) F)

noncomputable def FnPtrSpec.delete.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "delete" ) ) (Specs.delete.high_level_spec (programVariables := programVariables))

noncomputable def Specs.get_pre.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_pointer (CT_struct (CTN_named "tree") 0)))], (CT_pointer (CT_pointer (CT_struct (CTN_named "tree") 0)))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL t_left : tree,
ALL t_key : Int,
ALL t_value : Int,
ALL t_right : tree,
naive_C_Rules.HoareFun ([(CT_pointer (CT_pointer (CT_struct (CTN_named "tree") 0)))], (CT_pointer (CT_pointer (CT_struct (CTN_named "tree") 0))))
(fun (t : Int) =>
  (EX t_v : Int, EX t_v_left : Int, EX t_v_right : Int,
  “ (t_v ≠ (0 : Int)) ” &&
  “ (INT_MIN <= t_key) ” &&
  “ (t_key <= INT_MAX) ”
  &&  ((t) # Ptr |-> (t_v))
  ** ((&(((t_v) # struct "tree") ->ₛ "key")) # Int |-> (t_key))
  ** ((&(((t_v) # struct "tree") ->ₛ "value")) # Int |-> (t_value))
  ** ((&(((t_v) # struct "tree") ->ₛ "left")) # Ptr |-> (t_v_left))
  ** (store_tree t_v_left t_left)
  ** ((&(((t_v) # struct "tree") ->ₛ "right")) # Ptr |-> (t_v_right))
  ** (store_tree t_v_right t_right)))
(fun (t : Int) (retval : Int) =>
  (EX t_pt : partial_tree, EX ret_left : tree, EX retval_v : Int, EX retval_v_key : Int, EX retval_v_value : Int, EX retval_v_right : Int, EX retval_v_left : Int,
  “ (retval_v ≠ (0 : Int)) ” &&
  “ (INT_MIN <= retval_v_key) ” &&
  “ (retval_v_key <= INT_MAX) ” &&
  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).k) = retval_v_key) ” &&
  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).v) = retval_v_value) ” &&
  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).pt) = t_pt) ” &&
  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).l_tree) = ret_left) ” &&
  “ (retval_v_right = (0 : Int)) ”
  &&  ((retval) # Ptr |-> (retval_v))
  ** ((&(((retval_v) # struct "tree") ->ₛ "key")) # Int |-> (retval_v_key))
  ** ((&(((retval_v) # struct "tree") ->ₛ "value")) # Int |-> (retval_v_value))
  ** ((&(((retval_v) # struct "tree") ->ₛ "right")) # Ptr |-> (retval_v_right))
  ** (store_ptb retval t t_pt)
  ** ((&(((retval_v) # struct "tree") ->ₛ "left")) # Ptr |-> (retval_v_left))
  ** (store_tree retval_v_left ret_left))) F)

noncomputable def FnPtrSpec.get_pre.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "get_pre" ) ) (Specs.get_pre.default (programVariables := programVariables))

noncomputable def Specs.free_tree_node.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "tree") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "tree") 0))], (CT_basic CT_void))
(fun (b : Int) =>
  (EX k_2 : Int, EX v_2 : Int, EX l : Int, EX r : Int,
  ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (l))
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (r))))
(fun (b : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free_tree_node.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free_tree_node" ) ) (Specs.free_tree_node.default (programVariables := programVariables))

end SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program_spec
