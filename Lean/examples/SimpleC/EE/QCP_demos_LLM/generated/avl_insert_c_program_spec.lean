import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program
import SimpleC.EE.QCP_demos_LLM.generated.avl_def_h_program
import SimpleC.EE.QCP_demos_LLM.avl_shape

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program
open SimpleC.EE.QCP_demos_LLM.generated.avl_def_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance avl_insert_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.insert.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_pointer (CT_struct (CTN_named "tree") 0))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_pointer (CT_struct (CTN_named "tree") 0))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((p, (key, value)) : Int × Int × Int) =>
  (EX p_v : Int,
  ((p) # Ptr |-> (p_v))
  ** (store_tree_shape p_v)))
(fun ((p, (key, value)) : Int × Int × Int) (_ : Unit) =>
  (EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2))) F)

noncomputable def FnPtrSpec.insert.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "insert" ) ) (Specs.insert.default (programVariables := programVariables))

noncomputable def Specs.balance.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_pointer (CT_struct (CTN_named "tree") 0)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_pointer (CT_struct (CTN_named "tree") 0)))], (CT_basic CT_void))
(fun (p : Int) =>
  (EX p_v : Int,
  ((p) # Ptr |-> (p_v))
  ** (store_tree_shape p_v)))
(fun (p : Int) (_ : Unit) =>
  (EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2))) F)

noncomputable def FnPtrSpec.balance.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "balance" ) ) (Specs.balance.default (programVariables := programVariables))

noncomputable def Specs.balance_factor.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "tree") 0))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "tree") 0))], (CT_basic (CT_int Signed I32)))
(fun (root : Int) =>
  ((store_tree_shape root)))
(fun (root : Int) (retval : Int) =>
  ((“ (retval = (0 : Int)) ”
  &&  (store_tree_shape root))
  ||
  (EX k : Int, EX v : Int, EX h : Int, EX l : Int, EX r : Int,
  “ (retval >= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k v h l r)
  ** (store_non_empty_tree l)
  ** (store_tree_shape r))
  ||
  (EX k_2 : Int, EX v_2 : Int, EX h_2 : Int, EX l_2 : Int, EX r_2 : Int,
  “ (retval <= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k_2 v_2 h_2 l_2 r_2)
  ** (store_tree_shape l_2)
  ** (store_non_empty_tree r_2))
  ||
  (EX k_3 : Int, EX v_3 : Int, EX h_3 : Int, EX l_3 : Int, EX r_3 : Int, EX x : Int,
  “ (retval = x) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k_3 v_3 h_3 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_non_empty_tree r_3)))) F)

noncomputable def FnPtrSpec.balance_factor.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "balance_factor" ) ) (Specs.balance_factor.default (programVariables := programVariables))

noncomputable def Specs.rotateLR.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "tree") 0))], (CT_pointer (CT_struct (CTN_named "tree") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL k : Int,
ALL v : Int,
ALL h : Int,
ALL l : Int,
ALL r : Int,
ALL k1 : Int,
ALL v1 : Int,
ALL h1 : Int,
ALL l1 : Int,
ALL r1 : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "tree") 0))], (CT_pointer (CT_struct (CTN_named "tree") 0)))
(fun (root : Int) =>
  (“ (root ≠ (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ”
  &&  (single_tree_node root k v h l r)
  ** (single_tree_node l k1 v1 h1 l1 r1)
  ** (store_tree_shape r)
  ** (store_tree_shape l1)
  ** (store_non_empty_tree r1)))
(fun (root : Int) (retval : Int) =>
  (“ (retval = r1) ”
  &&  (store_non_empty_tree r1))) F)

noncomputable def FnPtrSpec.rotateLR.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "rotateLR" ) ) (Specs.rotateLR.default (programVariables := programVariables))

noncomputable def Specs.rotateRL.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "tree") 0))], (CT_pointer (CT_struct (CTN_named "tree") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL k : Int,
ALL v : Int,
ALL h : Int,
ALL l : Int,
ALL r : Int,
ALL k1 : Int,
ALL v1 : Int,
ALL h1 : Int,
ALL l1 : Int,
ALL r1 : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "tree") 0))], (CT_pointer (CT_struct (CTN_named "tree") 0)))
(fun (root : Int) =>
  (“ (root ≠ (0 : Int)) ” &&
  “ (r ≠ (0 : Int)) ”
  &&  (single_tree_node root k v h l r)
  ** (single_tree_node r k1 v1 h1 l1 r1)
  ** (store_tree_shape l)
  ** (store_non_empty_tree l1)
  ** (store_tree_shape r1)))
(fun (root : Int) (retval : Int) =>
  (“ (retval = l1) ”
  &&  (store_non_empty_tree l1))) F)

noncomputable def FnPtrSpec.rotateRL.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "rotateRL" ) ) (Specs.rotateRL.default (programVariables := programVariables))

noncomputable def Specs.rotateL.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "tree") 0))], (CT_pointer (CT_struct (CTN_named "tree") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : Int,
ALL r : Int,
ALL k : Int,
ALL v : Int,
ALL h : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "tree") 0))], (CT_pointer (CT_struct (CTN_named "tree") 0)))
(fun (root : Int) =>
  (“ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k v h l r)
  ** (store_tree_shape l)
  ** (store_non_empty_tree r)))
(fun (root : Int) (retval : Int) =>
  (“ (retval = r) ”
  &&  (store_non_empty_tree r))) F)

noncomputable def FnPtrSpec.rotateL.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "rotateL" ) ) (Specs.rotateL.default (programVariables := programVariables))

noncomputable def Specs.rotateR.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "tree") 0))], (CT_pointer (CT_struct (CTN_named "tree") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : Int,
ALL r : Int,
ALL k : Int,
ALL v : Int,
ALL h : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "tree") 0))], (CT_pointer (CT_struct (CTN_named "tree") 0)))
(fun (root : Int) =>
  (“ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k v h l r)
  ** (store_non_empty_tree l)
  ** (store_tree_shape r)))
(fun (root : Int) (retval : Int) =>
  (“ (retval = l) ”
  &&  (store_non_empty_tree l))) F)

noncomputable def FnPtrSpec.rotateR.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "rotateR" ) ) (Specs.rotateR.default (programVariables := programVariables))

noncomputable def Specs.update_height.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "tree") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "tree") 0))], (CT_basic CT_void))
(fun (root : Int) =>
  ((store_non_empty_tree root)))
(fun (root : Int) (_ : Unit) =>
  ((store_non_empty_tree root))) F)

noncomputable def FnPtrSpec.update_height.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "update_height" ) ) (Specs.update_height.default (programVariables := programVariables))

noncomputable def Specs.malloc_tree_node.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_pointer (CT_struct (CTN_named "tree") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_pointer (CT_struct (CTN_named "tree") 0)))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "tree") ->ₛ "key")) # Int |->_)
  ** ((&(((retval) # struct "tree") ->ₛ "height")) # UChar |->_)
  ** ((&(((retval) # struct "tree") ->ₛ "value")) # Int |->_)
  ** ((&(((retval) # struct "tree") ->ₛ "lchild")) # Ptr |->_)
  ** ((&(((retval) # struct "tree") ->ₛ "rchild")) # Ptr |->_))) F)

noncomputable def FnPtrSpec.malloc_tree_node.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc_tree_node" ) ) (Specs.malloc_tree_node.default (programVariables := programVariables))

end SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program_spec
