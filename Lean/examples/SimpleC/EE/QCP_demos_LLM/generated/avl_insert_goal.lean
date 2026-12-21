import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program
import SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program_spec
import SimpleC.EE.QCP_demos_LLM.generated.avl_def_h_program
import SimpleC.EE.QCP_demos_LLM.avl_shape

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.avl_insert_goal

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

local instance avl_insert_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def update_height_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) ,
  ((( &( "rh" ) )) # UChar |->_)
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
  ** (store_non_empty_tree root)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def update_height_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) ,
  ((( &( "lh" ) )) # UChar |->_)
  ** ((( &( "root" ) )) # Ptr |-> (root))
  ** (store_non_empty_tree root)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def update_height_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (tr = (make_tree (tr1) (tr2)))) (PreH4 : (root ≠ (0 : Int))) (PreH5 : ((0 : Int) <= 255)) (PreH6 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
  ** (store_tree l tr1)
  ** ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def update_height_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 <= 255)) (PreH2 : (h_2 >= (0 : Int))) (PreH3 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (tr = (make_tree (tr1) (tr2)))) (PreH8 : (root ≠ (0 : Int))) (PreH9 : ((0 : Int) <= 255)) (PreH10 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
  ** ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> (h_2))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def update_height_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (tr1 = empty)) (PreH2 : (l = (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (tr = (make_tree (tr1) (tr2)))) (PreH6 : (root ≠ (0 : Int))) (PreH7 : ((0 : Int) <= 255)) (PreH8 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
  ** ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def update_height_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : ((0 : Int) > h_2)) (PreH2 : (h_2 <= 255)) (PreH3 : (h_2 >= (0 : Int))) (PreH4 : (tr2 = (make_tree (tr1_2) (tr2_2)))) (PreH5 : (r ≠ (0 : Int))) (PreH6 : (tr1 = empty)) (PreH7 : (l = (0 : Int))) (PreH8 : (h <= 255)) (PreH9 : (h >= (0 : Int))) (PreH10 : (tr = (make_tree (tr1) (tr2)))) (PreH11 : (root ≠ (0 : Int))) (PreH12 : ((0 : Int) <= 255)) (PreH13 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "rh" ) )) # UChar |-> (h_2))
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ False ”

noncomputable def update_height_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (k_3 : Int) (v_3 : Int) (h_3 : Int) (l_3 : Int) (r_3 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_2 > h_3)) (PreH2 : (h_3 <= 255)) (PreH3 : (h_3 >= (0 : Int))) (PreH4 : (tr2 = (make_tree (tr1_3) (tr2_3)))) (PreH5 : (r ≠ (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (h <= 255)) (PreH11 : (h >= (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (root ≠ (0 : Int))) (PreH14 : ((0 : Int) <= 255)) (PreH15 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_3 v_3 h_3 l_3 r_3)
  ** (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "rh" ) )) # UChar |-> (h_3))
  ** ((( &( "lh" ) )) # UChar |-> (h_2))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ ((h_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (h_2 + 1)) ”

noncomputable def update_height_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (k_3 : Int) (v_3 : Int) (h_3 : Int) (l_3 : Int) (r_3 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_2 > h_3)) (PreH2 : (h_3 <= 255)) (PreH3 : (h_3 >= (0 : Int))) (PreH4 : (tr2 = (make_tree (tr1_3) (tr2_3)))) (PreH5 : (r ≠ (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (h <= 255)) (PreH11 : (h >= (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (root ≠ (0 : Int))) (PreH14 : ((0 : Int) <= 255)) (PreH15 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_3 v_3 h_3 l_3 r_3)
  ** (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "rh" ) )) # UChar |-> (h_3))
  ** ((( &( "lh" ) )) # UChar |-> (h_2))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def update_height_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 > (0 : Int))) (PreH2 : (r = (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH6 : (l ≠ (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (tr = (make_tree (tr1) (tr2)))) (PreH10 : (root ≠ (0 : Int))) (PreH11 : ((0 : Int) <= 255)) (PreH12 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
  ** ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> (h_2))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ ((h_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (h_2 + 1)) ”

noncomputable def update_height_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 > (0 : Int))) (PreH2 : (r = (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH6 : (l ≠ (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (tr = (make_tree (tr1) (tr2)))) (PreH10 : (root ≠ (0 : Int))) (PreH11 : ((0 : Int) <= 255)) (PreH12 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
  ** ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> (h_2))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def update_height_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (k_3 : Int) (v_3 : Int) (h_3 : Int) (l_3 : Int) (r_3 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_2 <= h_3)) (PreH2 : (h_3 <= 255)) (PreH3 : (h_3 >= (0 : Int))) (PreH4 : (tr2 = (make_tree (tr1_3) (tr2_3)))) (PreH5 : (r ≠ (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (h <= 255)) (PreH11 : (h >= (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (root ≠ (0 : Int))) (PreH14 : ((0 : Int) <= 255)) (PreH15 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_3 v_3 h_3 l_3 r_3)
  ** (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "rh" ) )) # UChar |-> (h_3))
  ** ((( &( "lh" ) )) # UChar |-> (h_2))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ ((h_3 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (h_3 + 1)) ”

noncomputable def update_height_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (k_3 : Int) (v_3 : Int) (h_3 : Int) (l_3 : Int) (r_3 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_2 <= h_3)) (PreH2 : (h_3 <= 255)) (PreH3 : (h_3 >= (0 : Int))) (PreH4 : (tr2 = (make_tree (tr1_3) (tr2_3)))) (PreH5 : (r ≠ (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (h <= 255)) (PreH11 : (h >= (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (root ≠ (0 : Int))) (PreH14 : ((0 : Int) <= 255)) (PreH15 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_3 v_3 h_3 l_3 r_3)
  ** (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "rh" ) )) # UChar |-> (h_3))
  ** ((( &( "lh" ) )) # UChar |-> (h_2))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def update_height_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : ((0 : Int) <= h_2)) (PreH2 : (h_2 <= 255)) (PreH3 : (h_2 >= (0 : Int))) (PreH4 : (tr2 = (make_tree (tr1_2) (tr2_2)))) (PreH5 : (r ≠ (0 : Int))) (PreH6 : (tr1 = empty)) (PreH7 : (l = (0 : Int))) (PreH8 : (h <= 255)) (PreH9 : (h >= (0 : Int))) (PreH10 : (tr = (make_tree (tr1) (tr2)))) (PreH11 : (root ≠ (0 : Int))) (PreH12 : ((0 : Int) <= 255)) (PreH13 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "rh" ) )) # UChar |-> (h_2))
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ ((h_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (h_2 + 1)) ”

noncomputable def update_height_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : ((0 : Int) <= h_2)) (PreH2 : (h_2 <= 255)) (PreH3 : (h_2 >= (0 : Int))) (PreH4 : (tr2 = (make_tree (tr1_2) (tr2_2)))) (PreH5 : (r ≠ (0 : Int))) (PreH6 : (tr1 = empty)) (PreH7 : (l = (0 : Int))) (PreH8 : (h <= 255)) (PreH9 : (h >= (0 : Int))) (PreH10 : (tr = (make_tree (tr1) (tr2)))) (PreH11 : (root ≠ (0 : Int))) (PreH12 : ((0 : Int) <= 255)) (PreH13 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "rh" ) )) # UChar |-> (h_2))
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def update_height_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 <= (0 : Int))) (PreH2 : (r = (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH6 : (l ≠ (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (tr = (make_tree (tr1) (tr2)))) (PreH10 : (root ≠ (0 : Int))) (PreH11 : ((0 : Int) <= 255)) (PreH12 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
  ** ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> (h_2))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ (((0 : Int) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + 1)) ”

noncomputable def update_height_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 <= (0 : Int))) (PreH2 : (r = (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH6 : (l ≠ (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (tr = (make_tree (tr1) (tr2)))) (PreH10 : (root ≠ (0 : Int))) (PreH11 : ((0 : Int) <= 255)) (PreH12 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
  ** ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> (h_2))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def update_height_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (r = (0 : Int))) (PreH2 : (tr1 = empty)) (PreH3 : (l = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (tr = (make_tree (tr1) (tr2)))) (PreH7 : (root ≠ (0 : Int))) (PreH8 : ((0 : Int) <= 255)) (PreH9 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
  ** ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ (((0 : Int) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + 1)) ”

noncomputable def update_height_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (r = (0 : Int))) (PreH2 : (tr1 = empty)) (PreH3 : (l = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (tr = (make_tree (tr1) (tr2)))) (PreH7 : (root ≠ (0 : Int))) (PreH8 : ((0 : Int) <= 255)) (PreH9 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
  ** ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def update_height_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (k_3 : Int) (v_3 : Int) (h_3 : Int) (l_3 : Int) (r_3 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_2 > h_3)) (PreH2 : (h_3 <= 255)) (PreH3 : (h_3 >= (0 : Int))) (PreH4 : (tr2 = (make_tree (tr1_3) (tr2_3)))) (PreH5 : (r ≠ (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (h <= 255)) (PreH11 : (h >= (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (root ≠ (0 : Int))) (PreH14 : ((0 : Int) <= 255)) (PreH15 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_3 v_3 h_3 l_3 r_3)
  ** (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v (unsigned_last_nbits ((h_2 + 1)) (8)) l r)
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
|--
  (store_non_empty_tree root)

noncomputable def update_height_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (tr2 = empty)) (PreH2 : (h_2 > (0 : Int))) (PreH3 : (r = (0 : Int))) (PreH4 : (h_2 <= 255)) (PreH5 : (h_2 >= (0 : Int))) (PreH6 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH7 : (l ≠ (0 : Int))) (PreH8 : (h <= 255)) (PreH9 : (h >= (0 : Int))) (PreH10 : (tr = (make_tree (tr1) (tr2)))) (PreH11 : (root ≠ (0 : Int))) (PreH12 : ((0 : Int) <= 255)) (PreH13 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v (unsigned_last_nbits ((h_2 + 1)) (8)) l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
|--
  (store_non_empty_tree root)

noncomputable def update_height_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (k_3 : Int) (v_3 : Int) (h_3 : Int) (l_3 : Int) (r_3 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_2 <= h_3)) (PreH2 : (h_3 <= 255)) (PreH3 : (h_3 >= (0 : Int))) (PreH4 : (tr2 = (make_tree (tr1_3) (tr2_3)))) (PreH5 : (r ≠ (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (h <= 255)) (PreH11 : (h >= (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (root ≠ (0 : Int))) (PreH14 : ((0 : Int) <= 255)) (PreH15 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_3 v_3 h_3 l_3 r_3)
  ** (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v (unsigned_last_nbits ((h_3 + 1)) (8)) l r)
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
|--
  (store_non_empty_tree root)

noncomputable def update_height_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : ((0 : Int) <= h_2)) (PreH2 : (h_2 <= 255)) (PreH3 : (h_2 >= (0 : Int))) (PreH4 : (tr2 = (make_tree (tr1_2) (tr2_2)))) (PreH5 : (r ≠ (0 : Int))) (PreH6 : (tr1 = empty)) (PreH7 : (l = (0 : Int))) (PreH8 : (h <= 255)) (PreH9 : (h >= (0 : Int))) (PreH10 : (tr = (make_tree (tr1) (tr2)))) (PreH11 : (root ≠ (0 : Int))) (PreH12 : ((0 : Int) <= 255)) (PreH13 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v (unsigned_last_nbits ((h_2 + 1)) (8)) l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
|--
  (store_non_empty_tree root)

noncomputable def update_height_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (tr2 = empty)) (PreH2 : (h_2 <= (0 : Int))) (PreH3 : (r = (0 : Int))) (PreH4 : (h_2 <= 255)) (PreH5 : (h_2 >= (0 : Int))) (PreH6 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH7 : (l ≠ (0 : Int))) (PreH8 : (h <= 255)) (PreH9 : (h >= (0 : Int))) (PreH10 : (tr = (make_tree (tr1) (tr2)))) (PreH11 : (root ≠ (0 : Int))) (PreH12 : ((0 : Int) <= 255)) (PreH13 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v ((0 : Int) + 1) l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
|--
  (store_non_empty_tree root)

noncomputable def update_height_return_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (tr2 = empty)) (PreH2 : (r = (0 : Int))) (PreH3 : (tr1 = empty)) (PreH4 : (l = (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (tr = (make_tree (tr1) (tr2)))) (PreH8 : (root ≠ (0 : Int))) (PreH9 : ((0 : Int) <= 255)) (PreH10 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node root k v ((0 : Int) + 1) l r)
|--
  (store_non_empty_tree root)

noncomputable def update_height_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) ,
  (store_non_empty_tree root)
|--
  EX tr : tree, EX k : Int, EX v : Int, EX h : Int, EX l : Int, EX r : Int, EX tr1 : tree, EX tr2 : tree,
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** (store_tree r tr2)
  ** (store_tree l tr1)

noncomputable def update_height_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (l ≠ (0 : Int))) (PreH2 : (h <= 255)) (PreH3 : (h >= (0 : Int))) (PreH4 : (tr = (make_tree (tr1) (tr2)))) (PreH5 : (root ≠ (0 : Int))) (PreH6 : ((0 : Int) <= 255)) (PreH7 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
  ** (store_tree l tr1)
|--
  EX k_2 : Int, EX v_2 : Int, EX h_2 : Int, EX l_2 : Int, EX r_2 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr1 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)

noncomputable def update_height_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 <= 255)) (PreH2 : (h_2 >= (0 : Int))) (PreH3 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (tr = (make_tree (tr1) (tr2)))) (PreH8 : (root ≠ (0 : Int))) (PreH9 : ((0 : Int) <= 255)) (PreH10 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
|--
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr1 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)

noncomputable def update_height_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 <= 255)) (PreH2 : (h_2 >= (0 : Int))) (PreH3 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (tr = (make_tree (tr1) (tr2)))) (PreH8 : (root ≠ (0 : Int))) (PreH9 : ((0 : Int) <= 255)) (PreH10 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
|--
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr1 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)

noncomputable def update_height_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (l = (0 : Int))) (PreH2 : (h <= 255)) (PreH3 : (h >= (0 : Int))) (PreH4 : (tr = (make_tree (tr1) (tr2)))) (PreH5 : (root ≠ (0 : Int))) (PreH6 : ((0 : Int) <= 255)) (PreH7 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
  ** (store_tree l tr1)
|--
  “ (tr1 = empty) ” &&
  “ (l = (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** (store_tree r tr2)

noncomputable def update_height_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (r ≠ (0 : Int))) (PreH2 : (h_2 <= 255)) (PreH3 : (h_2 >= (0 : Int))) (PreH4 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH5 : (l ≠ (0 : Int))) (PreH6 : (h <= 255)) (PreH7 : (h >= (0 : Int))) (PreH8 : (tr = (make_tree (tr1) (tr2)))) (PreH9 : (root ≠ (0 : Int))) (PreH10 : ((0 : Int) <= 255)) (PreH11 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
|--
  EX k_3 : Int, EX v_3 : Int, EX h_3 : Int, EX l_3 : Int, EX r_3 : Int, EX tr1_3 : tree, EX tr2_3 : tree,
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr2 = (make_tree (tr1_3) (tr2_3))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr1 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_3))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_3))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_3))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_3))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_3))
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)

noncomputable def update_height_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (k_3 : Int) (v_3 : Int) (h_3 : Int) (l_3 : Int) (r_3 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (tr2 = (make_tree (tr1_3) (tr2_3)))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH8 : (l ≠ (0 : Int))) (PreH9 : (h <= 255)) (PreH10 : (h >= (0 : Int))) (PreH11 : (tr = (make_tree (tr1) (tr2)))) (PreH12 : (root ≠ (0 : Int))) (PreH13 : ((0 : Int) <= 255)) (PreH14 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_3 v_3 h_3 l_3 r_3)
  ** (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
|--
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr2 = (make_tree (tr1_3) (tr2_3))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr1 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_3))
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_3))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_3))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_3))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_3))
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)

noncomputable def update_height_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (r ≠ (0 : Int))) (PreH2 : (tr1 = empty)) (PreH3 : (l = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (tr = (make_tree (tr1) (tr2)))) (PreH7 : (root ≠ (0 : Int))) (PreH8 : ((0 : Int) <= 255)) (PreH9 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
|--
  EX k_2 : Int, EX v_2 : Int, EX h_2 : Int, EX l_2 : Int, EX r_2 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr1 = empty) ” &&
  “ (l = (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)

noncomputable def update_height_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 <= 255)) (PreH2 : (h_2 >= (0 : Int))) (PreH3 : (tr2 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (tr1 = empty)) (PreH6 : (l = (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (tr = (make_tree (tr1) (tr2)))) (PreH10 : (root ≠ (0 : Int))) (PreH11 : ((0 : Int) <= 255)) (PreH12 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
|--
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr1 = empty) ” &&
  “ (l = (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)

noncomputable def update_height_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (k_3 : Int) (v_3 : Int) (h_3 : Int) (l_3 : Int) (r_3 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_2 > h_3)) (PreH2 : (h_3 <= 255)) (PreH3 : (h_3 >= (0 : Int))) (PreH4 : (tr2 = (make_tree (tr1_3) (tr2_3)))) (PreH5 : (r ≠ (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (h <= 255)) (PreH11 : (h >= (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (root ≠ (0 : Int))) (PreH14 : ((0 : Int) <= 255)) (PreH15 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_3 v_3 h_3 l_3 r_3)
  ** (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
|--
  “ (h_2 > h_3) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr2 = (make_tree (tr1_3) (tr2_3))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr1 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "height")) # UChar |->_)
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_3))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_3))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_3))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_3))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_3))
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)

noncomputable def update_height_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 > (0 : Int))) (PreH2 : (r = (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH6 : (l ≠ (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (tr = (make_tree (tr1) (tr2)))) (PreH10 : (root ≠ (0 : Int))) (PreH11 : ((0 : Int) <= 255)) (PreH12 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
|--
  “ (tr2 = empty) ” &&
  “ (h_2 > (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr1 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "height")) # UChar |->_)
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)

noncomputable def update_height_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (k_3 : Int) (v_3 : Int) (h_3 : Int) (l_3 : Int) (r_3 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_2 <= h_3)) (PreH2 : (h_3 <= 255)) (PreH3 : (h_3 >= (0 : Int))) (PreH4 : (tr2 = (make_tree (tr1_3) (tr2_3)))) (PreH5 : (r ≠ (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (h <= 255)) (PreH11 : (h >= (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (root ≠ (0 : Int))) (PreH14 : ((0 : Int) <= 255)) (PreH15 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_3 v_3 h_3 l_3 r_3)
  ** (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
|--
  “ (h_2 <= h_3) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr2 = (make_tree (tr1_3) (tr2_3))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr1 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "height")) # UChar |->_)
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_3))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_3))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_3))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_3))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_3))
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)

noncomputable def update_height_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : ((0 : Int) <= h_2)) (PreH2 : (h_2 <= 255)) (PreH3 : (h_2 >= (0 : Int))) (PreH4 : (tr2 = (make_tree (tr1_2) (tr2_2)))) (PreH5 : (r ≠ (0 : Int))) (PreH6 : (tr1 = empty)) (PreH7 : (l = (0 : Int))) (PreH8 : (h <= 255)) (PreH9 : (h >= (0 : Int))) (PreH10 : (tr = (make_tree (tr1) (tr2)))) (PreH11 : (root ≠ (0 : Int))) (PreH12 : ((0 : Int) <= 255)) (PreH13 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
|--
  “ ((0 : Int) <= h_2) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr1 = empty) ” &&
  “ (l = (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "height")) # UChar |->_)
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)

noncomputable def update_height_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 <= (0 : Int))) (PreH2 : (r = (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH6 : (l ≠ (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (tr = (make_tree (tr1) (tr2)))) (PreH10 : (root ≠ (0 : Int))) (PreH11 : ((0 : Int) <= 255)) (PreH12 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
|--
  “ (tr2 = empty) ” &&
  “ (h_2 <= (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr1 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "height")) # UChar |->_)
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)

noncomputable def update_height_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (r = (0 : Int))) (PreH2 : (tr1 = empty)) (PreH3 : (l = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (tr = (make_tree (tr1) (tr2)))) (PreH7 : (root ≠ (0 : Int))) (PreH8 : ((0 : Int) <= 255)) (PreH9 : ((0 : Int) >= (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
|--
  “ (tr2 = empty) ” &&
  “ (r = (0 : Int)) ” &&
  “ (tr1 = empty) ” &&
  “ (l = (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "height")) # UChar |->_)
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))

noncomputable def rotateR_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (h : Int) (root : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_3 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (tr_3 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (root ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH10 : (l ≠ (0 : Int))) (PreH11 : (root ≠ (0 : Int))) ,
  (store_non_empty_tree l)
|--
  “ (l = l) ”
  &&  (store_non_empty_tree l)

noncomputable def rotateR_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (k : Int) (v : Int) (h : Int) (root : Int) ,
forall (PreH1 : (root ≠ (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_non_empty_tree l)
  ** (store_tree_shape r)
|--
  EX tr : tree, EX tr_2 : tree, EX k_2 : Int, EX v_2 : Int, EX h_2 : Int, EX l_2 : Int, EX r_2 : Int, EX tr1 : tree, EX tr2 : tree,
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree r tr)

noncomputable def rotateR_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (k : Int) (v : Int) (h : Int) (root : Int) (tr : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH6 : (l ≠ (0 : Int))) (PreH7 : (root ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree r tr)
|--
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree r tr)

noncomputable def rotateR_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (k : Int) (v : Int) (h : Int) (root : Int) (tr : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH6 : (l ≠ (0 : Int))) (PreH7 : (root ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree r tr)
|--
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |->_)
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree r tr)

noncomputable def rotateR_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (k : Int) (v : Int) (h : Int) (root : Int) (tr : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH6 : (l ≠ (0 : Int))) (PreH7 : (root ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h r_2 r)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree r tr)
|--
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |->_)
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (r_2))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree r tr)

noncomputable def rotateR_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (k : Int) (v : Int) (h : Int) (root : Int) (tr : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH6 : (l ≠ (0 : Int))) (PreH7 : (root ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 root)
  ** (single_tree_node root k v h r_2 r)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree r tr)
|--
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (store_non_empty_tree root)
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (root))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree l_2 tr1)

noncomputable def rotateR_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (h : Int) (root : Int) (tr : tree) (tr_2 : tree) (k : Int) (v : Int) (h_2 : Int) (l_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH6 : (l ≠ (0 : Int))) (PreH7 : (root ≠ (0 : Int))) ,
  (single_tree_node l k v h_2 l_2 root)
  ** (store_non_empty_tree root)
  ** (store_tree l_2 tr1)
|--
  EX tr_3 : tree, EX h_3 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (store_non_empty_tree l)

noncomputable def rotateL_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (h : Int) (root : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_3 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (tr_3 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (root ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (root ≠ (0 : Int))) ,
  (store_non_empty_tree r)
|--
  “ (r = r) ”
  &&  (store_non_empty_tree r)

noncomputable def rotateL_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (k : Int) (v : Int) (h : Int) (root : Int) ,
forall (PreH1 : (root ≠ (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree_shape l)
  ** (store_non_empty_tree r)
|--
  EX tr : tree, EX tr_2 : tree, EX k_2 : Int, EX v_2 : Int, EX h_2 : Int, EX l_2 : Int, EX r_2 : Int, EX tr1 : tree, EX tr2 : tree,
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree l tr)

noncomputable def rotateL_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (k : Int) (v : Int) (h : Int) (root : Int) (tr : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH6 : (r ≠ (0 : Int))) (PreH7 : (root ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree l tr)
|--
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree l tr)

noncomputable def rotateL_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (k : Int) (v : Int) (h : Int) (root : Int) (tr : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH6 : (r ≠ (0 : Int))) (PreH7 : (root ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree l tr)
|--
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |->_)
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree l tr)

noncomputable def rotateL_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (k : Int) (v : Int) (h : Int) (root : Int) (tr : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH6 : (r ≠ (0 : Int))) (PreH7 : (root ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l l_2)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree l tr)
|--
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |->_)
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (l_2))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree l tr)

noncomputable def rotateL_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : Int) (r : Int) (k : Int) (v : Int) (h : Int) (root : Int) (tr : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH6 : (r ≠ (0 : Int))) (PreH7 : (root ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_2 root r_2)
  ** (single_tree_node root k v h l l_2)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree l tr)
|--
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (store_non_empty_tree root)
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (root))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2)

noncomputable def rotateL_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (r : Int) (h : Int) (root : Int) (tr : tree) (tr_2 : tree) (k : Int) (v : Int) (h_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH6 : (r ≠ (0 : Int))) (PreH7 : (root ≠ (0 : Int))) ,
  (single_tree_node r k v h_2 root r_2)
  ** (store_non_empty_tree root)
  ** (store_tree r_2 tr2)
|--
  EX tr_3 : tree, EX h_3 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (store_non_empty_tree r)

noncomputable def rotateRL_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (h : Int) (r : Int) (h1 : Int) (l1 : Int) (root : Int) (tr : tree) (tr_2 : tree) (tr_3 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_4 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (tr_4 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (l1 ≠ (0 : Int))) (PreH5 : (h1 <= 255)) (PreH6 : (h1 >= (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (h_2 <= 255)) (PreH10 : (h_2 >= (0 : Int))) (PreH11 : (tr_3 = (make_tree (tr1) (tr2)))) (PreH12 : (l1 ≠ (0 : Int))) (PreH13 : (root ≠ (0 : Int))) (PreH14 : (r ≠ (0 : Int))) ,
  (store_non_empty_tree l1)
|--
  “ (l1 = l1) ”
  &&  (store_non_empty_tree l1)

noncomputable def rotateRL_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (k1 : Int) (v1 : Int) (h1 : Int) (l1 : Int) (r1 : Int) (root : Int) ,
forall (PreH1 : (root ≠ (0 : Int))) (PreH2 : (r ≠ (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (single_tree_node r k1 v1 h1 l1 r1)
  ** (store_tree_shape l)
  ** (store_non_empty_tree l1)
  ** (store_tree_shape r1)
|--
  EX tr : tree, EX tr_2 : tree, EX tr_3 : tree, EX k_2 : Int, EX v_2 : Int, EX h_2 : Int, EX l_2 : Int, EX r_2 : Int, EX tr1 : tree, EX tr2 : tree,
  “ (h1 <= 255) ” &&
  “ (h1 >= (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1) (tr2))) ” &&
  “ (l1 ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ (r ≠ (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r1))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l1))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h1))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v1))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k1))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l1) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l1) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l1) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l1) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l1) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree r1 tr_2)
  ** (store_tree l tr)

noncomputable def rotateRL_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (k1 : Int) (v1 : Int) (h1 : Int) (l1 : Int) (r1 : Int) (root : Int) (tr : tree) (tr_2 : tree) (tr_3 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h1 <= 255)) (PreH2 : (h1 >= (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr_3 = (make_tree (tr1) (tr2)))) (PreH8 : (l1 ≠ (0 : Int))) (PreH9 : (root ≠ (0 : Int))) (PreH10 : (r ≠ (0 : Int))) ,
  (single_tree_node l1 k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (single_tree_node r k1 v1 h1 l1 r1)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree r1 tr_2)
  ** (store_tree l tr)
|--
  “ (r ≠ (0 : Int)) ” &&
  “ (h1 <= 255) ” &&
  “ (h1 >= (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1) (tr2))) ” &&
  “ (l1 ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ (r ≠ (0 : Int)) ”
  &&  (single_tree_node r k1 v1 h1 l1 r1)
  ** (store_non_empty_tree l1)
  ** (store_tree_shape r1)
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** (store_tree l tr)

noncomputable def rotateRL_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (h1 : Int) (l1 : Int) (root : Int) (tr : tree) (tr_2 : tree) (tr_3 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h1 <= 255)) (PreH2 : (h1 >= (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr_3 = (make_tree (tr1) (tr2)))) (PreH8 : (l1 ≠ (0 : Int))) (PreH9 : (root ≠ (0 : Int))) (PreH10 : (r ≠ (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_non_empty_tree l1)
  ** (store_tree l tr)
|--
  EX tr_4 : tree, EX k_2 : Int, EX v_2 : Int, EX h_3 : Int, EX l_2 : Int, EX r_2 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_4 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l1 ≠ (0 : Int)) ” &&
  “ (h1 <= 255) ” &&
  “ (h1 >= (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1) (tr2))) ” &&
  “ (l1 ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ (r ≠ (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |->_)
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l1) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l1) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l1) # struct "tree") ->ₛ "height")) # UChar |-> (h_3))
  ** ((&(((l1) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l1) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree l tr)

noncomputable def rotateRL_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (h1 : Int) (l1 : Int) (root : Int) (tr : tree) (tr_2 : tree) (tr_3 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_4 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (tr_4 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (l1 ≠ (0 : Int))) (PreH5 : (h1 <= 255)) (PreH6 : (h1 >= (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (h_2 <= 255)) (PreH10 : (h_2 >= (0 : Int))) (PreH11 : (tr_3 = (make_tree (tr1) (tr2)))) (PreH12 : (l1 ≠ (0 : Int))) (PreH13 : (root ≠ (0 : Int))) (PreH14 : (r ≠ (0 : Int))) ,
  (single_tree_node l1 k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node root k v h l l1)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree l tr)
|--
  “ (root ≠ (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_4 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l1 ≠ (0 : Int)) ” &&
  “ (h1 <= 255) ” &&
  “ (h1 >= (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1) (tr2))) ” &&
  “ (l1 ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ (r ≠ (0 : Int)) ”
  &&  (single_tree_node root k v h l l1)
  ** (store_tree_shape l)
  ** (store_non_empty_tree l1)

noncomputable def rotateLR_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (h : Int) (l : Int) (h1 : Int) (r1 : Int) (root : Int) (tr : tree) (tr_2 : tree) (tr_3 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_4 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (tr_4 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (r1 ≠ (0 : Int))) (PreH5 : (h1 <= 255)) (PreH6 : (h1 >= (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (h_2 <= 255)) (PreH10 : (h_2 >= (0 : Int))) (PreH11 : (tr_3 = (make_tree (tr1) (tr2)))) (PreH12 : (r1 ≠ (0 : Int))) (PreH13 : (root ≠ (0 : Int))) (PreH14 : (l ≠ (0 : Int))) ,
  (store_non_empty_tree r1)
|--
  “ (r1 = r1) ”
  &&  (store_non_empty_tree r1)

noncomputable def rotateLR_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (k1 : Int) (v1 : Int) (h1 : Int) (l1 : Int) (r1 : Int) (root : Int) ,
forall (PreH1 : (root ≠ (0 : Int))) (PreH2 : (l ≠ (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (single_tree_node l k1 v1 h1 l1 r1)
  ** (store_tree_shape r)
  ** (store_tree_shape l1)
  ** (store_non_empty_tree r1)
|--
  EX tr : tree, EX tr_2 : tree, EX tr_3 : tree, EX k_2 : Int, EX v_2 : Int, EX h_2 : Int, EX l_2 : Int, EX r_2 : Int, EX tr1 : tree, EX tr2 : tree,
  “ (h1 <= 255) ” &&
  “ (h1 >= (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1) (tr2))) ” &&
  “ (r1 ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r1))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l1))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h1))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v1))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k1))
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((r1) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((r1) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((r1) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((r1) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((r1) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree l1 tr_2)
  ** (store_tree r tr)

noncomputable def rotateLR_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (k1 : Int) (v1 : Int) (h1 : Int) (l1 : Int) (r1 : Int) (root : Int) (tr : tree) (tr_2 : tree) (tr_3 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h1 <= 255)) (PreH2 : (h1 >= (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr_3 = (make_tree (tr1) (tr2)))) (PreH8 : (r1 ≠ (0 : Int))) (PreH9 : (root ≠ (0 : Int))) (PreH10 : (l ≠ (0 : Int))) ,
  (single_tree_node r1 k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (single_tree_node l k1 v1 h1 l1 r1)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree l1 tr_2)
  ** (store_tree r tr)
|--
  “ (l ≠ (0 : Int)) ” &&
  “ (h1 <= 255) ” &&
  “ (h1 >= (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1) (tr2))) ” &&
  “ (r1 ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ”
  &&  (single_tree_node l k1 v1 h1 l1 r1)
  ** (store_tree_shape l1)
  ** (store_non_empty_tree r1)
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** (store_tree r tr)

noncomputable def rotateLR_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (h1 : Int) (r1 : Int) (root : Int) (tr : tree) (tr_2 : tree) (tr_3 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h1 <= 255)) (PreH2 : (h1 >= (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr_3 = (make_tree (tr1) (tr2)))) (PreH8 : (r1 ≠ (0 : Int))) (PreH9 : (root ≠ (0 : Int))) (PreH10 : (l ≠ (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_non_empty_tree r1)
  ** (store_tree r tr)
|--
  EX tr_4 : tree, EX k_2 : Int, EX v_2 : Int, EX h_3 : Int, EX l_2 : Int, EX r_2 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_4 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r1 ≠ (0 : Int)) ” &&
  “ (h1 <= 255) ” &&
  “ (h1 >= (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1) (tr2))) ” &&
  “ (r1 ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |->_)
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((r1) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((r1) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((r1) # struct "tree") ->ₛ "height")) # UChar |-> (h_3))
  ** ((&(((r1) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((r1) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr)

noncomputable def rotateLR_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (h1 : Int) (r1 : Int) (root : Int) (tr : tree) (tr_2 : tree) (tr_3 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_4 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (tr_4 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (r1 ≠ (0 : Int))) (PreH5 : (h1 <= 255)) (PreH6 : (h1 >= (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (h_2 <= 255)) (PreH10 : (h_2 >= (0 : Int))) (PreH11 : (tr_3 = (make_tree (tr1) (tr2)))) (PreH12 : (r1 ≠ (0 : Int))) (PreH13 : (root ≠ (0 : Int))) (PreH14 : (l ≠ (0 : Int))) ,
  (single_tree_node r1 k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node root k v h r1 r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr)
|--
  “ (root ≠ (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_4 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r1 ≠ (0 : Int)) ” &&
  “ (h1 <= 255) ” &&
  “ (h1 >= (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1) (tr2))) ” &&
  “ (r1 ≠ (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ”
  &&  (single_tree_node root k v h r1 r)
  ** (store_non_empty_tree r1)
  ** (store_tree_shape r)

noncomputable def balance_factor_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) ,
  ((( &( "rh" ) )) # UChar |->_)
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
  ** (store_tree_shape root)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_factor_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) ,
  ((( &( "lh" ) )) # UChar |->_)
  ** ((( &( "root" ) )) # Ptr |-> (root))
  ** (store_tree_shape root)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_factor_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) ,
  ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
  ** (store_tree_shape root)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_factor_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) ,
forall (PreH1 : (root = (0 : Int))) ,
  ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
  ** (store_tree_shape root)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_factor_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (tr = (make_tree (tr1) (tr2)))) (PreH4 : ((0 : Int) <= 255)) (PreH5 : ((0 : Int) >= (0 : Int))) (PreH6 : (root ≠ (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
  ** (store_tree l tr1)
  ** ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_factor_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 <= 255)) (PreH2 : (h_2 >= (0 : Int))) (PreH3 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (tr = (make_tree (tr1) (tr2)))) (PreH8 : ((0 : Int) <= 255)) (PreH9 : ((0 : Int) >= (0 : Int))) (PreH10 : (root ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
  ** ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> (h_2))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_factor_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (tr1 = empty)) (PreH2 : (l = (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (tr = (make_tree (tr1) (tr2)))) (PreH6 : ((0 : Int) <= 255)) (PreH7 : ((0 : Int) >= (0 : Int))) (PreH8 : (root ≠ (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
  ** ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_factor_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (r = (0 : Int))) (PreH2 : (tr1 = empty)) (PreH3 : (l = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (tr = (make_tree (tr1) (tr2)))) (PreH7 : ((0 : Int) <= 255)) (PreH8 : ((0 : Int) >= (0 : Int))) (PreH9 : (root ≠ (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
  ** ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ (((0 : Int) - (0 : Int)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) - (0 : Int))) ”

noncomputable def balance_factor_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (r = (0 : Int))) (PreH2 : (h_2 <= 255)) (PreH3 : (h_2 >= (0 : Int))) (PreH4 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH5 : (l ≠ (0 : Int))) (PreH6 : (h <= 255)) (PreH7 : (h >= (0 : Int))) (PreH8 : (tr = (make_tree (tr1) (tr2)))) (PreH9 : ((0 : Int) <= 255)) (PreH10 : ((0 : Int) >= (0 : Int))) (PreH11 : (root ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
  ** ((( &( "rh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # UChar |-> (h_2))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ ((h_2 - (0 : Int)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (h_2 - (0 : Int))) ”

noncomputable def balance_factor_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 <= 255)) (PreH2 : (h_2 >= (0 : Int))) (PreH3 : (tr2 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (tr1 = empty)) (PreH6 : (l = (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (tr = (make_tree (tr1) (tr2)))) (PreH10 : ((0 : Int) <= 255)) (PreH11 : ((0 : Int) >= (0 : Int))) (PreH12 : (root ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "rh" ) )) # UChar |-> (h_2))
  ** ((( &( "lh" ) )) # UChar |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ (((0 : Int) - h_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) - h_2)) ”

noncomputable def balance_factor_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (k_3 : Int) (v_3 : Int) (h_3 : Int) (l_3 : Int) (r_3 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (tr2 = (make_tree (tr1_3) (tr2_3)))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH8 : (l ≠ (0 : Int))) (PreH9 : (h <= 255)) (PreH10 : (h >= (0 : Int))) (PreH11 : (tr = (make_tree (tr1) (tr2)))) (PreH12 : ((0 : Int) <= 255)) (PreH13 : ((0 : Int) >= (0 : Int))) (PreH14 : (root ≠ (0 : Int))) ,
  (single_tree_node r k_3 v_3 h_3 l_3 r_3)
  ** (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "rh" ) )) # UChar |-> (h_3))
  ** ((( &( "lh" ) )) # UChar |-> (h_2))
  ** ((( &( "root" ) )) # Ptr |-> (root))
|--
  “ ((h_2 - h_3) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (h_2 - h_3)) ”

noncomputable def balance_factor_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (k_3 : Int) (v_3 : Int) (h_3 : Int) (l_3 : Int) (r_3 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (tr2 = (make_tree (tr1_3) (tr2_3)))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH8 : (l ≠ (0 : Int))) (PreH9 : (h <= 255)) (PreH10 : (h >= (0 : Int))) (PreH11 : (tr = (make_tree (tr1) (tr2)))) (PreH12 : ((0 : Int) <= 255)) (PreH13 : ((0 : Int) >= (0 : Int))) (PreH14 : (root ≠ (0 : Int))) ,
  (single_tree_node r k_3 v_3 h_3 l_3 r_3)
  ** (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
|--
  (“ ((h_2 - h_3) = (0 : Int)) ”
  &&  (store_tree_shape root))
  ||
  (EX k_4 : Int, EX v_4 : Int, EX h_4 : Int, EX l_4 : Int, EX r_4 : Int,
  “ ((h_2 - h_3) >= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k_4 v_4 h_4 l_4 r_4)
  ** (store_non_empty_tree l_4)
  ** (store_tree_shape r_4))
  ||
  (EX k_5 : Int, EX v_5 : Int, EX h_5 : Int, EX l_5 : Int, EX r_5 : Int,
  “ ((h_2 - h_3) <= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k_5 v_5 h_5 l_5 r_5)
  ** (store_tree_shape l_5)
  ** (store_non_empty_tree r_5))
  ||
  (EX k_6 : Int, EX v_6 : Int, EX h_6 : Int, EX l_6 : Int, EX r_6 : Int, EX x : Int,
  “ ((h_2 - h_3) = x) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k_6 v_6 h_6 l_6 r_6)
  ** (store_non_empty_tree l_6)
  ** (store_non_empty_tree r_6))

noncomputable def balance_factor_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 <= 255)) (PreH2 : (h_2 >= (0 : Int))) (PreH3 : (tr2 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (tr1 = empty)) (PreH6 : (l = (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (tr = (make_tree (tr1) (tr2)))) (PreH10 : ((0 : Int) <= 255)) (PreH11 : ((0 : Int) >= (0 : Int))) (PreH12 : (root ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
|--
  (“ (((0 : Int) - h_2) = (0 : Int)) ”
  &&  (store_tree_shape root))
  ||
  (EX k_3 : Int, EX v_3 : Int, EX h_3 : Int, EX l_3 : Int, EX r_3 : Int,
  “ (((0 : Int) - h_2) >= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k_3 v_3 h_3 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_tree_shape r_3))
  ||
  (EX k_4 : Int, EX v_4 : Int, EX h_4 : Int, EX l_4 : Int, EX r_4 : Int,
  “ (((0 : Int) - h_2) <= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k_4 v_4 h_4 l_4 r_4)
  ** (store_tree_shape l_4)
  ** (store_non_empty_tree r_4))
  ||
  (EX k_5 : Int, EX v_5 : Int, EX h_5 : Int, EX l_5 : Int, EX r_5 : Int, EX x : Int,
  “ (((0 : Int) - h_2) = x) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k_5 v_5 h_5 l_5 r_5)
  ** (store_non_empty_tree l_5)
  ** (store_non_empty_tree r_5))

noncomputable def balance_factor_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (r = (0 : Int))) (PreH2 : (h_2 <= 255)) (PreH3 : (h_2 >= (0 : Int))) (PreH4 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH5 : (l ≠ (0 : Int))) (PreH6 : (h <= 255)) (PreH7 : (h >= (0 : Int))) (PreH8 : (tr = (make_tree (tr1) (tr2)))) (PreH9 : ((0 : Int) <= 255)) (PreH10 : ((0 : Int) >= (0 : Int))) (PreH11 : (root ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
|--
  (“ ((h_2 - (0 : Int)) = (0 : Int)) ”
  &&  (store_tree_shape root))
  ||
  (EX k_3 : Int, EX v_3 : Int, EX h_3 : Int, EX l_3 : Int, EX r_3 : Int,
  “ ((h_2 - (0 : Int)) >= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k_3 v_3 h_3 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_tree_shape r_3))
  ||
  (EX k_4 : Int, EX v_4 : Int, EX h_4 : Int, EX l_4 : Int, EX r_4 : Int,
  “ ((h_2 - (0 : Int)) <= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k_4 v_4 h_4 l_4 r_4)
  ** (store_tree_shape l_4)
  ** (store_non_empty_tree r_4))
  ||
  (EX k_5 : Int, EX v_5 : Int, EX h_5 : Int, EX l_5 : Int, EX r_5 : Int, EX x : Int,
  “ ((h_2 - (0 : Int)) = x) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k_5 v_5 h_5 l_5 r_5)
  ** (store_non_empty_tree l_5)
  ** (store_non_empty_tree r_5))

noncomputable def balance_factor_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (r = (0 : Int))) (PreH2 : (tr1 = empty)) (PreH3 : (l = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (tr = (make_tree (tr1) (tr2)))) (PreH7 : ((0 : Int) <= 255)) (PreH8 : ((0 : Int) >= (0 : Int))) (PreH9 : (root ≠ (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
|--
  (“ (((0 : Int) - (0 : Int)) = (0 : Int)) ”
  &&  (store_tree_shape root))
  ||
  (EX k_2 : Int, EX v_2 : Int, EX h_2 : Int, EX l_2 : Int, EX r_2 : Int,
  “ (((0 : Int) - (0 : Int)) >= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k_2 v_2 h_2 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_tree_shape r_2))
  ||
  (EX k_3 : Int, EX v_3 : Int, EX h_3 : Int, EX l_3 : Int, EX r_3 : Int,
  “ (((0 : Int) - (0 : Int)) <= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k_3 v_3 h_3 l_3 r_3)
  ** (store_tree_shape l_3)
  ** (store_non_empty_tree r_3))
  ||
  (EX k_4 : Int, EX v_4 : Int, EX h_4 : Int, EX l_4 : Int, EX r_4 : Int, EX x : Int,
  “ (((0 : Int) - (0 : Int)) = x) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  (single_tree_node root k_4 v_4 h_4 l_4 r_4)
  ** (store_non_empty_tree l_4)
  ** (store_non_empty_tree r_4))

noncomputable def balance_factor_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) ,
forall (PreH1 : (root = (0 : Int))) ,
  (store_tree_shape root)
|--
  “ ((0 : Int) = (0 : Int)) ”
  &&  (store_tree_shape root)

noncomputable def balance_factor_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) ,
forall (PreH1 : (root ≠ (0 : Int))) ,
  (store_tree_shape root)
|--
  EX tr : tree, EX k : Int, EX v : Int, EX h : Int, EX l : Int, EX r : Int, EX tr1 : tree, EX tr2 : tree,
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** (store_tree r tr2)
  ** (store_tree l tr1)

noncomputable def balance_factor_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (l ≠ (0 : Int))) (PreH2 : (h <= 255)) (PreH3 : (h >= (0 : Int))) (PreH4 : (tr = (make_tree (tr1) (tr2)))) (PreH5 : ((0 : Int) <= 255)) (PreH6 : ((0 : Int) >= (0 : Int))) (PreH7 : (root ≠ (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
  ** (store_tree l tr1)
|--
  EX k_2 : Int, EX v_2 : Int, EX h_2 : Int, EX l_2 : Int, EX r_2 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr1 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)

noncomputable def balance_factor_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 <= 255)) (PreH2 : (h_2 >= (0 : Int))) (PreH3 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (tr = (make_tree (tr1) (tr2)))) (PreH8 : ((0 : Int) <= 255)) (PreH9 : ((0 : Int) >= (0 : Int))) (PreH10 : (root ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
|--
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr1 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)

noncomputable def balance_factor_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 <= 255)) (PreH2 : (h_2 >= (0 : Int))) (PreH3 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (tr = (make_tree (tr1) (tr2)))) (PreH8 : ((0 : Int) <= 255)) (PreH9 : ((0 : Int) >= (0 : Int))) (PreH10 : (root ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
|--
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr1 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)

noncomputable def balance_factor_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (l = (0 : Int))) (PreH2 : (h <= 255)) (PreH3 : (h >= (0 : Int))) (PreH4 : (tr = (make_tree (tr1) (tr2)))) (PreH5 : ((0 : Int) <= 255)) (PreH6 : ((0 : Int) >= (0 : Int))) (PreH7 : (root ≠ (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
  ** (store_tree l tr1)
|--
  “ (tr1 = empty) ” &&
  “ (l = (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** (store_tree r tr2)

noncomputable def balance_factor_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (r ≠ (0 : Int))) (PreH2 : (h_2 <= 255)) (PreH3 : (h_2 >= (0 : Int))) (PreH4 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH5 : (l ≠ (0 : Int))) (PreH6 : (h <= 255)) (PreH7 : (h >= (0 : Int))) (PreH8 : (tr = (make_tree (tr1) (tr2)))) (PreH9 : ((0 : Int) <= 255)) (PreH10 : ((0 : Int) >= (0 : Int))) (PreH11 : (root ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** (store_tree r tr2)
|--
  EX k_3 : Int, EX v_3 : Int, EX h_3 : Int, EX l_3 : Int, EX r_3 : Int, EX tr1_3 : tree, EX tr2_3 : tree,
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr2 = (make_tree (tr1_3) (tr2_3))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr1 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_3))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_3))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_3))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_3))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_3))
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)

noncomputable def balance_factor_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (k_3 : Int) (v_3 : Int) (h_3 : Int) (l_3 : Int) (r_3 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (tr2 = (make_tree (tr1_3) (tr2_3)))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr1 = (make_tree (tr1_2) (tr2_2)))) (PreH8 : (l ≠ (0 : Int))) (PreH9 : (h <= 255)) (PreH10 : (h >= (0 : Int))) (PreH11 : (tr = (make_tree (tr1) (tr2)))) (PreH12 : ((0 : Int) <= 255)) (PreH13 : ((0 : Int) >= (0 : Int))) (PreH14 : (root ≠ (0 : Int))) ,
  (single_tree_node r k_3 v_3 h_3 l_3 r_3)
  ** (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
|--
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr2 = (make_tree (tr1_3) (tr2_3))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr1 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_3))
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_3))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_3))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_3))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_3))
  ** (store_tree r_3 tr2_3)
  ** (store_tree l_3 tr1_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)

noncomputable def balance_factor_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (r ≠ (0 : Int))) (PreH2 : (tr1 = empty)) (PreH3 : (l = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (tr = (make_tree (tr1) (tr2)))) (PreH7 : ((0 : Int) <= 255)) (PreH8 : ((0 : Int) >= (0 : Int))) (PreH9 : (root ≠ (0 : Int))) ,
  (single_tree_node root k v h l r)
  ** (store_tree r tr2)
|--
  EX k_2 : Int, EX v_2 : Int, EX h_2 : Int, EX l_2 : Int, EX r_2 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr1 = empty) ” &&
  “ (l = (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)

noncomputable def balance_factor_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (root : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_2 <= 255)) (PreH2 : (h_2 >= (0 : Int))) (PreH3 : (tr2 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (tr1 = empty)) (PreH6 : (l = (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (tr = (make_tree (tr1) (tr2)))) (PreH10 : ((0 : Int) <= 255)) (PreH11 : ((0 : Int) >= (0 : Int))) (PreH12 : (root ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node root k v h l r)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
|--
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr1 = empty) ” &&
  “ (l = (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ ((0 : Int) <= 255) ” &&
  “ ((0 : Int) >= (0 : Int)) ” &&
  “ (root ≠ (0 : Int)) ”
  &&  ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((root) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((root) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((root) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((root) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((root) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)

noncomputable def balance_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) ,
  ((( &( "rh" ) )) # Int |->_)
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
  ** (store_tree_shape p_v)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) ,
  ((( &( "lh" ) )) # Int |->_)
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
  ** (store_tree_shape p_v)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) ,
  (store_tree_shape p_v)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def balance_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) ,
forall (PreH1 : (retval >= (0 : Int))) (PreH2 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_tree_shape r)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def balance_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_non_empty_tree r)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def balance_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) ,
forall (PreH1 : (retval = x)) (PreH2 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_non_empty_tree r)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def balance_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) ,
forall (PreH1 : (retval > 1)) (PreH2 : (retval = (0 : Int))) ,
  (store_tree_shape p_v)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) ,
forall (PreH1 : (retval > 1)) (PreH2 : (retval <= (0 : Int))) (PreH3 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_non_empty_tree r)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (h <= 255)) (PreH3 : (h >= (0 : Int))) (PreH4 : (h_2 <= 255)) (PreH5 : (h_2 >= (0 : Int))) (PreH6 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH7 : (l ≠ (0 : Int))) (PreH8 : (retval > 1)) (PreH9 : (retval >= (0 : Int))) (PreH10 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_tree r tr)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (l ≠ (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH8 : (l ≠ (0 : Int))) (PreH9 : (retval > 1)) (PreH10 : (retval >= (0 : Int))) (PreH11 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_tree_shape r_2)
  ** (store_tree r tr)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (l ≠ (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH8 : (l ≠ (0 : Int))) (PreH9 : (retval > 1)) (PreH10 : (retval >= (0 : Int))) (PreH11 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_tree_shape l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree r tr)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (x : Int) ,
forall (PreH1 : (retval_2 = x)) (PreH2 : (l ≠ (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH8 : (l ≠ (0 : Int))) (PreH9 : (retval > 1)) (PreH10 : (retval >= (0 : Int))) (PreH11 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree r tr)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (h <= 255)) (PreH3 : (h >= (0 : Int))) (PreH4 : (h_2 <= 255)) (PreH5 : (h_2 >= (0 : Int))) (PreH6 : (h_3 <= 255)) (PreH7 : (h_3 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH9 : (r ≠ (0 : Int))) (PreH10 : (tr = (make_tree (tr1) (tr2)))) (PreH11 : (l ≠ (0 : Int))) (PreH12 : (retval > 1)) (PreH13 : (retval = x)) (PreH14 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (l ≠ (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (h_3 <= 255)) (PreH8 : (h_3 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (tr = (make_tree (tr1) (tr2)))) (PreH12 : (l ≠ (0 : Int))) (PreH13 : (retval > 1)) (PreH14 : (retval = x)) (PreH15 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_tree_shape r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (l ≠ (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (h_3 <= 255)) (PreH8 : (h_3 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (tr = (make_tree (tr1) (tr2)))) (PreH12 : (l ≠ (0 : Int))) (PreH13 : (retval > 1)) (PreH14 : (retval = x)) (PreH15 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_tree_shape l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) (x_2 : Int) ,
forall (PreH1 : (retval_2 = x_2)) (PreH2 : (l ≠ (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (h_3 <= 255)) (PreH8 : (h_3 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (tr = (make_tree (tr1) (tr2)))) (PreH12 : (l ≠ (0 : Int))) (PreH13 : (retval > 1)) (PreH14 : (retval = x)) (PreH15 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 = (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH8 : (l ≠ (0 : Int))) (PreH9 : (retval > 1)) (PreH10 : (retval >= (0 : Int))) (PreH11 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_tree r tr)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (retval > 1)) (PreH11 : (retval >= (0 : Int))) (PreH12 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_tree_shape l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree r tr)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 = (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (h_3 <= 255)) (PreH8 : (h_3 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (tr = (make_tree (tr1) (tr2)))) (PreH12 : (l ≠ (0 : Int))) (PreH13 : (retval > 1)) (PreH14 : (retval = x)) (PreH15 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval > 1)) (PreH15 : (retval = x)) (PreH16 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_tree_shape l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 = (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH8 : (l ≠ (0 : Int))) (PreH9 : (retval > 1)) (PreH10 : (retval >= (0 : Int))) (PreH11 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_tree r tr)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (retval > 1)) (PreH11 : (retval >= (0 : Int))) (PreH12 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_tree_shape r_2)
  ** (store_tree r tr)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (retval > 1)) (PreH11 : (retval >= (0 : Int))) (PreH12 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_tree_shape l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree r tr)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (x : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 = x)) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (retval > 1)) (PreH11 : (retval >= (0 : Int))) (PreH12 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree r tr)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 = (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (h_3 <= 255)) (PreH8 : (h_3 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (tr = (make_tree (tr1) (tr2)))) (PreH12 : (l ≠ (0 : Int))) (PreH13 : (retval > 1)) (PreH14 : (retval = x)) (PreH15 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval > 1)) (PreH15 : (retval = x)) (PreH16 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_tree_shape r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval > 1)) (PreH15 : (retval = x)) (PreH16 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_tree_shape l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) (x_2 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 = x_2)) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval > 1)) (PreH15 : (retval = x)) (PreH16 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (retval > 1)) (PreH11 : (retval >= (0 : Int))) (PreH12 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_tree r tr)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 >= (0 : Int))) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH10 : (l ≠ (0 : Int))) (PreH11 : (retval > 1)) (PreH12 : (retval >= (0 : Int))) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_tree_shape r_2)
  ** (store_tree r tr)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval > 1)) (PreH15 : (retval = x)) (PreH16 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 >= (0 : Int))) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (h_3 <= 255)) (PreH10 : (h_3 >= (0 : Int))) (PreH11 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH12 : (r ≠ (0 : Int))) (PreH13 : (tr = (make_tree (tr1) (tr2)))) (PreH14 : (l ≠ (0 : Int))) (PreH15 : (retval > 1)) (PreH16 : (retval = x)) (PreH17 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_tree_shape r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((( &( "lbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) ,
forall (PreH1 : (retval <= 1)) (PreH2 : (retval = x)) (PreH3 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_non_empty_tree r)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def balance_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) ,
forall (PreH1 : (retval <= 1)) (PreH2 : (retval <= (0 : Int))) (PreH3 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_non_empty_tree r)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def balance_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) ,
forall (PreH1 : (retval <= 1)) (PreH2 : (retval >= (0 : Int))) (PreH3 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_tree_shape r)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def balance_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) ,
forall (PreH1 : (retval <= 1)) (PreH2 : (retval = (0 : Int))) ,
  (store_tree_shape p_v)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def balance_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) ,
forall (PreH1 : (retval <= 1)) (PreH2 : (retval = (0 : Int))) ,
  (store_tree_shape p_v)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def balance_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) ,
forall (PreH1 : (retval <= 1)) (PreH2 : (retval >= (0 : Int))) (PreH3 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_tree_shape r)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def balance_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) ,
forall (PreH1 : (retval <= 1)) (PreH2 : (retval <= (0 : Int))) (PreH3 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_non_empty_tree r)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def balance_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) ,
forall (PreH1 : (retval <= 1)) (PreH2 : (retval = x)) (PreH3 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_non_empty_tree r)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def balance_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) ,
forall (PreH1 : (retval < (-1))) (PreH2 : (retval <= 1)) (PreH3 : (retval = (0 : Int))) ,
  (store_tree_shape p_v)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) ,
forall (PreH1 : (retval < (-1))) (PreH2 : (retval <= 1)) (PreH3 : (retval >= (0 : Int))) (PreH4 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_tree_shape r)
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (h <= 255)) (PreH3 : (h >= (0 : Int))) (PreH4 : (h_2 <= 255)) (PreH5 : (h_2 >= (0 : Int))) (PreH6 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH7 : (r ≠ (0 : Int))) (PreH8 : (retval < (-1))) (PreH9 : (retval <= 1)) (PreH10 : (retval <= (0 : Int))) (PreH11 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape r)
  ** (store_tree l tr)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (r ≠ (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH8 : (r ≠ (0 : Int))) (PreH9 : (retval < (-1))) (PreH10 : (retval <= 1)) (PreH11 : (retval <= (0 : Int))) (PreH12 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_tree_shape r_2)
  ** (store_tree l tr)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (r ≠ (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH8 : (r ≠ (0 : Int))) (PreH9 : (retval < (-1))) (PreH10 : (retval <= 1)) (PreH11 : (retval <= (0 : Int))) (PreH12 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_tree_shape l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree l tr)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (x : Int) ,
forall (PreH1 : (retval_2 = x)) (PreH2 : (r ≠ (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH8 : (r ≠ (0 : Int))) (PreH9 : (retval < (-1))) (PreH10 : (retval <= 1)) (PreH11 : (retval <= (0 : Int))) (PreH12 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree l tr)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (h <= 255)) (PreH3 : (h >= (0 : Int))) (PreH4 : (h_2 <= 255)) (PreH5 : (h_2 >= (0 : Int))) (PreH6 : (h_3 <= 255)) (PreH7 : (h_3 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH9 : (r ≠ (0 : Int))) (PreH10 : (tr = (make_tree (tr1) (tr2)))) (PreH11 : (l ≠ (0 : Int))) (PreH12 : (retval < (-1))) (PreH13 : (retval <= 1)) (PreH14 : (retval = x)) (PreH15 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (store_tree_shape r)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (r ≠ (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (h_3 <= 255)) (PreH8 : (h_3 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (tr = (make_tree (tr1) (tr2)))) (PreH12 : (l ≠ (0 : Int))) (PreH13 : (retval < (-1))) (PreH14 : (retval <= 1)) (PreH15 : (retval = x)) (PreH16 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_tree_shape r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (r ≠ (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (h_3 <= 255)) (PreH8 : (h_3 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (tr = (make_tree (tr1) (tr2)))) (PreH12 : (l ≠ (0 : Int))) (PreH13 : (retval < (-1))) (PreH14 : (retval <= 1)) (PreH15 : (retval = x)) (PreH16 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_tree_shape l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) (x_2 : Int) ,
forall (PreH1 : (retval_2 = x_2)) (PreH2 : (r ≠ (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (h_3 <= 255)) (PreH8 : (h_3 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (tr = (make_tree (tr1) (tr2)))) (PreH12 : (l ≠ (0 : Int))) (PreH13 : (retval < (-1))) (PreH14 : (retval <= 1)) (PreH15 : (retval = x)) (PreH16 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 = (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH8 : (r ≠ (0 : Int))) (PreH9 : (retval < (-1))) (PreH10 : (retval <= 1)) (PreH11 : (retval <= (0 : Int))) (PreH12 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape r)
  ** (store_tree l tr)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (r ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (r ≠ (0 : Int))) (PreH10 : (retval < (-1))) (PreH11 : (retval <= 1)) (PreH12 : (retval <= (0 : Int))) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_tree_shape r_2)
  ** (store_tree l tr)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 = (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (h_3 <= 255)) (PreH8 : (h_3 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (tr = (make_tree (tr1) (tr2)))) (PreH12 : (l ≠ (0 : Int))) (PreH13 : (retval < (-1))) (PreH14 : (retval <= 1)) (PreH15 : (retval = x)) (PreH16 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (store_tree_shape r)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (r ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval < (-1))) (PreH15 : (retval <= 1)) (PreH16 : (retval = x)) (PreH17 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_tree_shape r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 = (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH8 : (r ≠ (0 : Int))) (PreH9 : (retval < (-1))) (PreH10 : (retval <= 1)) (PreH11 : (retval <= (0 : Int))) (PreH12 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape r)
  ** (store_tree l tr)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (r ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (r ≠ (0 : Int))) (PreH10 : (retval < (-1))) (PreH11 : (retval <= 1)) (PreH12 : (retval <= (0 : Int))) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_tree_shape r_2)
  ** (store_tree l tr)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (r ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (r ≠ (0 : Int))) (PreH10 : (retval < (-1))) (PreH11 : (retval <= 1)) (PreH12 : (retval <= (0 : Int))) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_tree_shape l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree l tr)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (x : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 = x)) (PreH3 : (r ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (r ≠ (0 : Int))) (PreH10 : (retval < (-1))) (PreH11 : (retval <= 1)) (PreH12 : (retval <= (0 : Int))) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree l tr)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 = (0 : Int))) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (h_2 <= 255)) (PreH6 : (h_2 >= (0 : Int))) (PreH7 : (h_3 <= 255)) (PreH8 : (h_3 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (tr = (make_tree (tr1) (tr2)))) (PreH12 : (l ≠ (0 : Int))) (PreH13 : (retval < (-1))) (PreH14 : (retval <= 1)) (PreH15 : (retval = x)) (PreH16 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (store_tree_shape r)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (r ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval < (-1))) (PreH15 : (retval <= 1)) (PreH16 : (retval = x)) (PreH17 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_tree_shape r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (r ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval < (-1))) (PreH15 : (retval <= 1)) (PreH16 : (retval = x)) (PreH17 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_tree_shape l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) (x_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 = x_2)) (PreH3 : (r ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval < (-1))) (PreH15 : (retval <= 1)) (PreH16 : (retval = x)) (PreH17 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def balance_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (r ≠ (0 : Int))) (PreH10 : (retval < (-1))) (PreH11 : (retval <= 1)) (PreH12 : (retval <= (0 : Int))) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape r)
  ** (store_tree l tr)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 <= (0 : Int))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (retval < (-1))) (PreH12 : (retval <= 1)) (PreH13 : (retval <= (0 : Int))) (PreH14 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_tree_shape l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree l tr)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_65 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval < (-1))) (PreH15 : (retval <= 1)) (PreH16 : (retval = x)) (PreH17 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (store_tree_shape r)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_safety_wit_66 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 <= (0 : Int))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (h_3 <= 255)) (PreH10 : (h_3 >= (0 : Int))) (PreH11 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH12 : (r ≠ (0 : Int))) (PreH13 : (tr = (make_tree (tr1) (tr2)))) (PreH14 : (l ≠ (0 : Int))) (PreH15 : (retval < (-1))) (PreH16 : (retval <= 1)) (PreH17 : (retval = x)) (PreH18 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_tree_shape l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((( &( "rbf" ) )) # Int |-> (retval_2))
  ** ((( &( "bf" ) )) # Int |-> (retval))
  ** ((( &( "rh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "lh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (p_v))
|--
  “ False ”

noncomputable def balance_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (r ≠ (0 : Int))) (PreH10 : (retval < (-1))) (PreH11 : (retval <= 1)) (PreH12 : (retval <= (0 : Int))) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape r)
  ** (store_tree l tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 >= (0 : Int))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (retval < (-1))) (PreH12 : (retval <= 1)) (PreH13 : (retval <= (0 : Int))) (PreH14 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_tree_shape r_2)
  ** (store_tree l tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 <= (0 : Int))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (retval < (-1))) (PreH12 : (retval <= 1)) (PreH13 : (retval <= (0 : Int))) (PreH14 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_tree_shape l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree l tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (x : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 = x)) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (retval < (-1))) (PreH12 : (retval <= 1)) (PreH13 : (retval <= (0 : Int))) (PreH14 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree l tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval < (-1))) (PreH15 : (retval <= 1)) (PreH16 : (retval = x)) (PreH17 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (store_tree_shape r)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 >= (0 : Int))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (h_3 <= 255)) (PreH10 : (h_3 >= (0 : Int))) (PreH11 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH12 : (r ≠ (0 : Int))) (PreH13 : (tr = (make_tree (tr1) (tr2)))) (PreH14 : (l ≠ (0 : Int))) (PreH15 : (retval < (-1))) (PreH16 : (retval <= 1)) (PreH17 : (retval = x)) (PreH18 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_tree_shape r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 <= (0 : Int))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (h_3 <= 255)) (PreH10 : (h_3 >= (0 : Int))) (PreH11 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH12 : (r ≠ (0 : Int))) (PreH13 : (tr = (make_tree (tr1) (tr2)))) (PreH14 : (l ≠ (0 : Int))) (PreH15 : (retval < (-1))) (PreH16 : (retval <= 1)) (PreH17 : (retval = x)) (PreH18 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_tree_shape l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) (x_2 : Int) ,
forall (PreH1 : (retval_2 <= (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 = x_2)) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (h_3 <= 255)) (PreH10 : (h_3 >= (0 : Int))) (PreH11 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH12 : (r ≠ (0 : Int))) (PreH13 : (tr = (make_tree (tr1) (tr2)))) (PreH14 : (l ≠ (0 : Int))) (PreH15 : (retval < (-1))) (PreH16 : (retval <= 1)) (PreH17 : (retval = x)) (PreH18 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (h_3 : Int) (l : Int) (tr_3 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (retval_2 > (0 : Int))) (PreH4 : (retval_2 >= (0 : Int))) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (r ≠ (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (h_2 <= 255)) (PreH10 : (h_2 >= (0 : Int))) (PreH11 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH12 : (r ≠ (0 : Int))) (PreH13 : (retval < (-1))) (PreH14 : (retval <= 1)) (PreH15 : (retval <= (0 : Int))) (PreH16 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree l)
  ** ((p) # Ptr |-> (l))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (h_3 : Int) (l : Int) (r_2 : Int) (x : Int) (tr_3 : tree) (h_4 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (h_4 <= 255)) (PreH4 : (h_4 >= (0 : Int))) (PreH5 : (tr_3 = (make_tree (tr1_2) (tr2_2)))) (PreH6 : (r_2 ≠ (0 : Int))) (PreH7 : (retval_2 > (0 : Int))) (PreH8 : (retval_2 >= (0 : Int))) (PreH9 : (retval_2 = x)) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (h <= 255)) (PreH12 : (h >= (0 : Int))) (PreH13 : (h_2 <= 255)) (PreH14 : (h_2 >= (0 : Int))) (PreH15 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH16 : (r ≠ (0 : Int))) (PreH17 : (retval < (-1))) (PreH18 : (retval <= 1)) (PreH19 : (retval <= (0 : Int))) (PreH20 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree l)
  ** ((p) # Ptr |-> (l))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (h_4 : Int) (l_2 : Int) (tr_3 : tree) ,
forall (PreH1 : (h_4 <= 255)) (PreH2 : (h_4 >= (0 : Int))) (PreH3 : (retval_2 > (0 : Int))) (PreH4 : (retval_2 >= (0 : Int))) (PreH5 : (retval_2 >= (0 : Int))) (PreH6 : (r ≠ (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (h_2 <= 255)) (PreH10 : (h_2 >= (0 : Int))) (PreH11 : (h_3 <= 255)) (PreH12 : (h_3 >= (0 : Int))) (PreH13 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH14 : (r ≠ (0 : Int))) (PreH15 : (tr = (make_tree (tr1) (tr2)))) (PreH16 : (l ≠ (0 : Int))) (PreH17 : (retval < (-1))) (PreH18 : (retval <= 1)) (PreH19 : (retval = x)) (PreH20 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree l_2)
  ** ((p) # Ptr |-> (l_2))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (h_4 : Int) (l_2 : Int) (r_2 : Int) (x_2 : Int) (tr_3 : tree) (h_5 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_4 <= 255)) (PreH2 : (h_4 >= (0 : Int))) (PreH3 : (h_5 <= 255)) (PreH4 : (h_5 >= (0 : Int))) (PreH5 : (tr_3 = (make_tree (tr1_3) (tr2_3)))) (PreH6 : (r_2 ≠ (0 : Int))) (PreH7 : (retval_2 > (0 : Int))) (PreH8 : (retval_2 >= (0 : Int))) (PreH9 : (retval_2 = x_2)) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (h <= 255)) (PreH12 : (h >= (0 : Int))) (PreH13 : (h_2 <= 255)) (PreH14 : (h_2 >= (0 : Int))) (PreH15 : (h_3 <= 255)) (PreH16 : (h_3 >= (0 : Int))) (PreH17 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH18 : (r ≠ (0 : Int))) (PreH19 : (tr = (make_tree (tr1) (tr2)))) (PreH20 : (l ≠ (0 : Int))) (PreH21 : (retval < (-1))) (PreH22 : (retval <= 1)) (PreH23 : (retval = x)) (PreH24 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree l_2)
  ** ((p) # Ptr |-> (l_2))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (h_3 : Int) (r_2 : Int) (tr_3 : tree) (tr_4 : tree) (h_4 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (h_4 <= 255)) (PreH4 : (h_4 >= (0 : Int))) (PreH5 : (tr_4 = (make_tree (tr1_2) (tr2_2)))) (PreH6 : (r_2 ≠ (0 : Int))) (PreH7 : (retval_2 < (0 : Int))) (PreH8 : (retval_2 <= (0 : Int))) (PreH9 : (r ≠ (0 : Int))) (PreH10 : (h <= 255)) (PreH11 : (h >= (0 : Int))) (PreH12 : (h_2 <= 255)) (PreH13 : (h_2 >= (0 : Int))) (PreH14 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH15 : (r ≠ (0 : Int))) (PreH16 : (retval < (-1))) (PreH17 : (retval <= 1)) (PreH18 : (retval <= (0 : Int))) (PreH19 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree r)
  ** ((p) # Ptr |-> (r))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (h_3 : Int) (l : Int) (r_2 : Int) (x : Int) (tr_3 : tree) (h_4 : Int) (tr1_2 : tree) (tr2_2 : tree) (tr_4 : tree) (h_5 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (h_4 <= 255)) (PreH4 : (h_4 >= (0 : Int))) (PreH5 : (h_5 <= 255)) (PreH6 : (h_5 >= (0 : Int))) (PreH7 : (tr_4 = (make_tree (tr1_3) (tr2_3)))) (PreH8 : (r_2 ≠ (0 : Int))) (PreH9 : (tr_3 = (make_tree (tr1_2) (tr2_2)))) (PreH10 : (l ≠ (0 : Int))) (PreH11 : (retval_2 < (0 : Int))) (PreH12 : (retval_2 = x)) (PreH13 : (r ≠ (0 : Int))) (PreH14 : (h <= 255)) (PreH15 : (h >= (0 : Int))) (PreH16 : (h_2 <= 255)) (PreH17 : (h_2 >= (0 : Int))) (PreH18 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH19 : (r ≠ (0 : Int))) (PreH20 : (retval < (-1))) (PreH21 : (retval <= 1)) (PreH22 : (retval <= (0 : Int))) (PreH23 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree r)
  ** ((p) # Ptr |-> (r))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (h_4 : Int) (r_2 : Int) (tr_3 : tree) (tr_4 : tree) (h_5 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_4 <= 255)) (PreH2 : (h_4 >= (0 : Int))) (PreH3 : (h_5 <= 255)) (PreH4 : (h_5 >= (0 : Int))) (PreH5 : (tr_4 = (make_tree (tr1_3) (tr2_3)))) (PreH6 : (r_2 ≠ (0 : Int))) (PreH7 : (retval_2 < (0 : Int))) (PreH8 : (retval_2 <= (0 : Int))) (PreH9 : (r ≠ (0 : Int))) (PreH10 : (h <= 255)) (PreH11 : (h >= (0 : Int))) (PreH12 : (h_2 <= 255)) (PreH13 : (h_2 >= (0 : Int))) (PreH14 : (h_3 <= 255)) (PreH15 : (h_3 >= (0 : Int))) (PreH16 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH17 : (r ≠ (0 : Int))) (PreH18 : (tr = (make_tree (tr1) (tr2)))) (PreH19 : (l ≠ (0 : Int))) (PreH20 : (retval < (-1))) (PreH21 : (retval <= 1)) (PreH22 : (retval = x)) (PreH23 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree r)
  ** ((p) # Ptr |-> (r))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (h_4 : Int) (l_2 : Int) (r_2 : Int) (x_2 : Int) (tr_3 : tree) (h_5 : Int) (tr1_3 : tree) (tr2_3 : tree) (tr_4 : tree) (h_6 : Int) (tr1_4 : tree) (tr2_4 : tree) ,
forall (PreH1 : (h_4 <= 255)) (PreH2 : (h_4 >= (0 : Int))) (PreH3 : (h_5 <= 255)) (PreH4 : (h_5 >= (0 : Int))) (PreH5 : (h_6 <= 255)) (PreH6 : (h_6 >= (0 : Int))) (PreH7 : (tr_4 = (make_tree (tr1_4) (tr2_4)))) (PreH8 : (r_2 ≠ (0 : Int))) (PreH9 : (tr_3 = (make_tree (tr1_3) (tr2_3)))) (PreH10 : (l_2 ≠ (0 : Int))) (PreH11 : (retval_2 < (0 : Int))) (PreH12 : (retval_2 = x_2)) (PreH13 : (r ≠ (0 : Int))) (PreH14 : (h <= 255)) (PreH15 : (h >= (0 : Int))) (PreH16 : (h_2 <= 255)) (PreH17 : (h_2 >= (0 : Int))) (PreH18 : (h_3 <= 255)) (PreH19 : (h_3 >= (0 : Int))) (PreH20 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH21 : (r ≠ (0 : Int))) (PreH22 : (tr = (make_tree (tr1) (tr2)))) (PreH23 : (l ≠ (0 : Int))) (PreH24 : (retval < (-1))) (PreH25 : (retval <= 1)) (PreH26 : (retval = x)) (PreH27 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree r)
  ** ((p) # Ptr |-> (r))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (retval > 1)) (PreH11 : (retval >= (0 : Int))) (PreH12 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_tree r tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 >= (0 : Int))) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH10 : (l ≠ (0 : Int))) (PreH11 : (retval > 1)) (PreH12 : (retval >= (0 : Int))) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_tree_shape r_2)
  ** (store_tree r tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 <= (0 : Int))) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH10 : (l ≠ (0 : Int))) (PreH11 : (retval > 1)) (PreH12 : (retval >= (0 : Int))) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_tree_shape l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree r tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (x : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 = x)) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH10 : (l ≠ (0 : Int))) (PreH11 : (retval > 1)) (PreH12 : (retval >= (0 : Int))) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree r tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 = (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval > 1)) (PreH15 : (retval = x)) (PreH16 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 >= (0 : Int))) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (h_3 <= 255)) (PreH10 : (h_3 >= (0 : Int))) (PreH11 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH12 : (r ≠ (0 : Int))) (PreH13 : (tr = (make_tree (tr1) (tr2)))) (PreH14 : (l ≠ (0 : Int))) (PreH15 : (retval > 1)) (PreH16 : (retval = x)) (PreH17 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_tree_shape r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 <= (0 : Int))) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (h_3 <= 255)) (PreH10 : (h_3 >= (0 : Int))) (PreH11 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH12 : (r ≠ (0 : Int))) (PreH13 : (tr = (make_tree (tr1) (tr2)))) (PreH14 : (l ≠ (0 : Int))) (PreH15 : (retval > 1)) (PreH16 : (retval = x)) (PreH17 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_tree_shape l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) (x_2 : Int) ,
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 = x_2)) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (h_3 <= 255)) (PreH10 : (h_3 >= (0 : Int))) (PreH11 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH12 : (r ≠ (0 : Int))) (PreH13 : (tr = (make_tree (tr1) (tr2)))) (PreH14 : (l ≠ (0 : Int))) (PreH15 : (retval > 1)) (PreH16 : (retval = x)) (PreH17 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (l : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (h_3 : Int) (r : Int) (tr_3 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (retval_2 < (0 : Int))) (PreH4 : (retval_2 <= (0 : Int))) (PreH5 : (retval_2 <= (0 : Int))) (PreH6 : (l ≠ (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (h_2 <= 255)) (PreH10 : (h_2 >= (0 : Int))) (PreH11 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH12 : (l ≠ (0 : Int))) (PreH13 : (retval > 1)) (PreH14 : (retval >= (0 : Int))) (PreH15 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree r)
  ** ((p) # Ptr |-> (r))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (l : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (h_3 : Int) (l_2 : Int) (r : Int) (x : Int) (tr_3 : tree) (h_4 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (h_4 <= 255)) (PreH4 : (h_4 >= (0 : Int))) (PreH5 : (tr_3 = (make_tree (tr1_2) (tr2_2)))) (PreH6 : (l_2 ≠ (0 : Int))) (PreH7 : (retval_2 < (0 : Int))) (PreH8 : (retval_2 <= (0 : Int))) (PreH9 : (retval_2 = x)) (PreH10 : (l ≠ (0 : Int))) (PreH11 : (h <= 255)) (PreH12 : (h >= (0 : Int))) (PreH13 : (h_2 <= 255)) (PreH14 : (h_2 >= (0 : Int))) (PreH15 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH16 : (l ≠ (0 : Int))) (PreH17 : (retval > 1)) (PreH18 : (retval >= (0 : Int))) (PreH19 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree r)
  ** ((p) # Ptr |-> (r))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (h_4 : Int) (r_2 : Int) (tr_3 : tree) ,
forall (PreH1 : (h_4 <= 255)) (PreH2 : (h_4 >= (0 : Int))) (PreH3 : (retval_2 < (0 : Int))) (PreH4 : (retval_2 <= (0 : Int))) (PreH5 : (retval_2 <= (0 : Int))) (PreH6 : (l ≠ (0 : Int))) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (h_2 <= 255)) (PreH10 : (h_2 >= (0 : Int))) (PreH11 : (h_3 <= 255)) (PreH12 : (h_3 >= (0 : Int))) (PreH13 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH14 : (r ≠ (0 : Int))) (PreH15 : (tr = (make_tree (tr1) (tr2)))) (PreH16 : (l ≠ (0 : Int))) (PreH17 : (retval > 1)) (PreH18 : (retval = x)) (PreH19 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree r_2)
  ** ((p) # Ptr |-> (r_2))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (h_4 : Int) (l_2 : Int) (r_2 : Int) (x_2 : Int) (tr_3 : tree) (h_5 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_4 <= 255)) (PreH2 : (h_4 >= (0 : Int))) (PreH3 : (h_5 <= 255)) (PreH4 : (h_5 >= (0 : Int))) (PreH5 : (tr_3 = (make_tree (tr1_3) (tr2_3)))) (PreH6 : (l_2 ≠ (0 : Int))) (PreH7 : (retval_2 < (0 : Int))) (PreH8 : (retval_2 <= (0 : Int))) (PreH9 : (retval_2 = x_2)) (PreH10 : (l ≠ (0 : Int))) (PreH11 : (h <= 255)) (PreH12 : (h >= (0 : Int))) (PreH13 : (h_2 <= 255)) (PreH14 : (h_2 >= (0 : Int))) (PreH15 : (h_3 <= 255)) (PreH16 : (h_3 >= (0 : Int))) (PreH17 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH18 : (r ≠ (0 : Int))) (PreH19 : (tr = (make_tree (tr1) (tr2)))) (PreH20 : (l ≠ (0 : Int))) (PreH21 : (retval > 1)) (PreH22 : (retval = x)) (PreH23 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree r_2)
  ** ((p) # Ptr |-> (r_2))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (l : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (h_3 : Int) (l_2 : Int) (tr_3 : tree) (tr_4 : tree) (h_4 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (h_4 <= 255)) (PreH4 : (h_4 >= (0 : Int))) (PreH5 : (tr_4 = (make_tree (tr1_2) (tr2_2)))) (PreH6 : (l_2 ≠ (0 : Int))) (PreH7 : (retval_2 > (0 : Int))) (PreH8 : (retval_2 >= (0 : Int))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (h <= 255)) (PreH11 : (h >= (0 : Int))) (PreH12 : (h_2 <= 255)) (PreH13 : (h_2 >= (0 : Int))) (PreH14 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH15 : (l ≠ (0 : Int))) (PreH16 : (retval > 1)) (PreH17 : (retval >= (0 : Int))) (PreH18 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree l)
  ** ((p) # Ptr |-> (l))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (l : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (h_3 : Int) (l_2 : Int) (r : Int) (x : Int) (tr_3 : tree) (h_4 : Int) (tr1_2 : tree) (tr2_2 : tree) (tr_4 : tree) (h_5 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_3 <= 255)) (PreH2 : (h_3 >= (0 : Int))) (PreH3 : (h_4 <= 255)) (PreH4 : (h_4 >= (0 : Int))) (PreH5 : (h_5 <= 255)) (PreH6 : (h_5 >= (0 : Int))) (PreH7 : (tr_4 = (make_tree (tr1_3) (tr2_3)))) (PreH8 : (r ≠ (0 : Int))) (PreH9 : (tr_3 = (make_tree (tr1_2) (tr2_2)))) (PreH10 : (l_2 ≠ (0 : Int))) (PreH11 : (retval_2 > (0 : Int))) (PreH12 : (retval_2 = x)) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (h <= 255)) (PreH15 : (h >= (0 : Int))) (PreH16 : (h_2 <= 255)) (PreH17 : (h_2 >= (0 : Int))) (PreH18 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH19 : (l ≠ (0 : Int))) (PreH20 : (retval > 1)) (PreH21 : (retval >= (0 : Int))) (PreH22 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree l)
  ** ((p) # Ptr |-> (l))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (h_4 : Int) (l_2 : Int) (tr_3 : tree) (tr_4 : tree) (h_5 : Int) (tr1_3 : tree) (tr2_3 : tree) ,
forall (PreH1 : (h_4 <= 255)) (PreH2 : (h_4 >= (0 : Int))) (PreH3 : (h_5 <= 255)) (PreH4 : (h_5 >= (0 : Int))) (PreH5 : (tr_4 = (make_tree (tr1_3) (tr2_3)))) (PreH6 : (l_2 ≠ (0 : Int))) (PreH7 : (retval_2 > (0 : Int))) (PreH8 : (retval_2 >= (0 : Int))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (h <= 255)) (PreH11 : (h >= (0 : Int))) (PreH12 : (h_2 <= 255)) (PreH13 : (h_2 >= (0 : Int))) (PreH14 : (h_3 <= 255)) (PreH15 : (h_3 >= (0 : Int))) (PreH16 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH17 : (r ≠ (0 : Int))) (PreH18 : (tr = (make_tree (tr1) (tr2)))) (PreH19 : (l ≠ (0 : Int))) (PreH20 : (retval > 1)) (PreH21 : (retval = x)) (PreH22 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree l)
  ** ((p) # Ptr |-> (l))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (h_4 : Int) (l_2 : Int) (r_2 : Int) (x_2 : Int) (tr_3 : tree) (h_5 : Int) (tr1_3 : tree) (tr2_3 : tree) (tr_4 : tree) (h_6 : Int) (tr1_4 : tree) (tr2_4 : tree) ,
forall (PreH1 : (h_4 <= 255)) (PreH2 : (h_4 >= (0 : Int))) (PreH3 : (h_5 <= 255)) (PreH4 : (h_5 >= (0 : Int))) (PreH5 : (h_6 <= 255)) (PreH6 : (h_6 >= (0 : Int))) (PreH7 : (tr_4 = (make_tree (tr1_4) (tr2_4)))) (PreH8 : (r_2 ≠ (0 : Int))) (PreH9 : (tr_3 = (make_tree (tr1_3) (tr2_3)))) (PreH10 : (l_2 ≠ (0 : Int))) (PreH11 : (retval_2 > (0 : Int))) (PreH12 : (retval_2 = x_2)) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (h <= 255)) (PreH15 : (h >= (0 : Int))) (PreH16 : (h_2 <= 255)) (PreH17 : (h_2 >= (0 : Int))) (PreH18 : (h_3 <= 255)) (PreH19 : (h_3 >= (0 : Int))) (PreH20 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH21 : (r ≠ (0 : Int))) (PreH22 : (tr = (make_tree (tr1) (tr2)))) (PreH23 : (l ≠ (0 : Int))) (PreH24 : (retval > 1)) (PreH25 : (retval = x)) (PreH26 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree l)
  ** ((p) # Ptr |-> (l))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) ,
forall (PreH1 : (retval >= (-1))) (PreH2 : (retval <= 1)) (PreH3 : (retval = (0 : Int))) ,
  (store_tree_shape p_v)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) ,
forall (PreH1 : (retval >= (-1))) (PreH2 : (retval <= 1)) (PreH3 : (retval >= (0 : Int))) (PreH4 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_tree_shape r)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) ,
forall (PreH1 : (retval >= (-1))) (PreH2 : (retval <= 1)) (PreH3 : (retval <= (0 : Int))) (PreH4 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_non_empty_tree r)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_return_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) ,
forall (PreH1 : (retval >= (-1))) (PreH2 : (retval <= 1)) (PreH3 : (retval = x)) (PreH4 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_non_empty_tree r)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def balance_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) ,
  ((p) # Ptr |-> (p_v))
  ** (store_tree_shape p_v)
|--
  (store_tree_shape p_v)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) ,
forall (PreH1 : (retval > 1)) (PreH2 : (retval >= (0 : Int))) (PreH3 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_tree_shape r)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr : tree, EX tr_2 : tree, EX k_2 : Int, EX v_2 : Int, EX h_2 : Int, EX l_2 : Int, EX r_2 : Int, EX tr1 : tree, EX tr2 : tree,
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval > 1) ” &&
  “ (retval >= (0 : Int)) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  ((&(((p_v) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((p_v) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((p_v) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((p_v) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((p_v) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree r tr)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH6 : (l ≠ (0 : Int))) (PreH7 : (retval > 1)) (PreH8 : (retval >= (0 : Int))) (PreH9 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree r tr)
  ** ((p) # Ptr |-> (p_v))
|--
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval > 1) ” &&
  “ (retval >= (0 : Int)) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (store_tree_shape l)
  ** ((&(((p_v) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((p_v) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((p_v) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((p_v) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((p_v) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** (store_tree r tr)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) ,
forall (PreH1 : (retval > 1)) (PreH2 : (retval = x)) (PreH3 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_non_empty_tree r)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr : tree, EX k_2 : Int, EX v_2 : Int, EX h_2 : Int, EX l_2 : Int, EX r_2 : Int, EX tr1 : tree, EX tr2 : tree, EX tr_2 : tree, EX k_3 : Int, EX v_3 : Int, EX h_3 : Int, EX l_3 : Int, EX r_3 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval > 1) ” &&
  “ (retval = x) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  ((&(((p_v) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((p_v) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((p_v) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((p_v) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((p_v) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_3))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_3))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_3))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_3))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_3))
  ** (store_tree r_3 tr2_2)
  ** (store_tree l_3 tr1_2)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_3 : Int) (v_3 : Int) (h_3 : Int) (l_3 : Int) (r_3 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (h_3 <= 255)) (PreH6 : (h_3 >= (0 : Int))) (PreH7 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH8 : (r ≠ (0 : Int))) (PreH9 : (tr = (make_tree (tr1) (tr2)))) (PreH10 : (l ≠ (0 : Int))) (PreH11 : (retval > 1)) (PreH12 : (retval = x)) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_3 v_3 h_3 l_3 r_3)
  ** (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (store_tree r_3 tr2_2)
  ** (store_tree l_3 tr1_2)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval > 1) ” &&
  “ (retval = x) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (store_tree_shape l)
  ** ((&(((p_v) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((p_v) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((p_v) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((p_v) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((p_v) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_3))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_3))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_3))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_3))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_3))
  ** (store_tree r_3 tr2_2)
  ** (store_tree l_3 tr1_2)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (retval > 1)) (PreH11 : (retval >= (0 : Int))) (PreH12 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_tree_shape r_2)
  ** (store_tree r tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree, EX tr_4 : tree, EX h_4 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (h_4 <= 255) ” &&
  “ (h_4 >= (0 : Int)) ” &&
  “ (tr_4 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l_2 ≠ (0 : Int)) ” &&
  “ (retval_2 > (0 : Int)) ” &&
  “ (retval_2 >= (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval > 1) ” &&
  “ (retval >= (0 : Int)) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_tree_shape r)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (x : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 = x)) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (l ≠ (0 : Int))) (PreH10 : (retval > 1)) (PreH11 : (retval >= (0 : Int))) (PreH12 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree r tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree, EX h_4 : Int, EX tr1_2 : tree, EX tr2_2 : tree, EX tr_4 : tree, EX h_5 : Int, EX tr1_3 : tree, EX tr2_3 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (h_4 <= 255) ” &&
  “ (h_4 >= (0 : Int)) ” &&
  “ (h_5 <= 255) ” &&
  “ (h_5 >= (0 : Int)) ” &&
  “ (tr_4 = (make_tree (tr1_3) (tr2_3))) ” &&
  “ (r_2 ≠ (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l_2 ≠ (0 : Int)) ” &&
  “ (retval_2 > (0 : Int)) ” &&
  “ (retval_2 = x) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval > 1) ” &&
  “ (retval >= (0 : Int)) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_tree_shape r)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval > 1)) (PreH15 : (retval = x)) (PreH16 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_tree_shape r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree, EX tr_4 : tree, EX h_5 : Int, EX tr1_3 : tree, EX tr2_3 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (h_4 <= 255) ” &&
  “ (h_4 >= (0 : Int)) ” &&
  “ (h_5 <= 255) ” &&
  “ (h_5 >= (0 : Int)) ” &&
  “ (tr_4 = (make_tree (tr1_3) (tr2_3))) ” &&
  “ (l_3 ≠ (0 : Int)) ” &&
  “ (retval_2 > (0 : Int)) ” &&
  “ (retval_2 >= (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval > 1) ” &&
  “ (retval = x) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_tree_shape r)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) (x_2 : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 = x_2)) (PreH3 : (l ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval > 1)) (PreH15 : (retval = x)) (PreH16 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree, EX h_5 : Int, EX tr1_3 : tree, EX tr2_3 : tree, EX tr_4 : tree, EX h_6 : Int, EX tr1_4 : tree, EX tr2_4 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (h_4 <= 255) ” &&
  “ (h_4 >= (0 : Int)) ” &&
  “ (h_5 <= 255) ” &&
  “ (h_5 >= (0 : Int)) ” &&
  “ (h_6 <= 255) ” &&
  “ (h_6 >= (0 : Int)) ” &&
  “ (tr_4 = (make_tree (tr1_4) (tr2_4))) ” &&
  “ (r_3 ≠ (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1_3) (tr2_3))) ” &&
  “ (l_3 ≠ (0 : Int)) ” &&
  “ (retval_2 > (0 : Int)) ” &&
  “ (retval_2 = x_2) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval > 1) ” &&
  “ (retval = x) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_tree_shape r)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 <= (0 : Int))) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH10 : (l ≠ (0 : Int))) (PreH11 : (retval > 1)) (PreH12 : (retval >= (0 : Int))) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_tree_shape l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree r tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (retval_2 < (0 : Int)) ” &&
  “ (retval_2 <= (0 : Int)) ” &&
  “ (retval_2 <= (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval > 1) ” &&
  “ (retval >= (0 : Int)) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_tree_shape r)
  ** (store_tree_shape l_2)
  ** (store_non_empty_tree r_2)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (x : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 = x)) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH10 : (l ≠ (0 : Int))) (PreH11 : (retval > 1)) (PreH12 : (retval >= (0 : Int))) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree r tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree, EX h_4 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (h_4 <= 255) ” &&
  “ (h_4 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l_2 ≠ (0 : Int)) ” &&
  “ (retval_2 < (0 : Int)) ” &&
  “ (retval_2 <= (0 : Int)) ” &&
  “ (retval_2 = x) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval > 1) ” &&
  “ (retval >= (0 : Int)) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_2 v_2 h_3 l_2 r_2)
  ** (store_tree_shape r)
  ** (store_tree_shape l_2)
  ** (store_non_empty_tree r_2)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 <= (0 : Int))) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (h_3 <= 255)) (PreH10 : (h_3 >= (0 : Int))) (PreH11 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH12 : (r ≠ (0 : Int))) (PreH13 : (tr = (make_tree (tr1) (tr2)))) (PreH14 : (l ≠ (0 : Int))) (PreH15 : (retval > 1)) (PreH16 : (retval = x)) (PreH17 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_tree_shape l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h_4 <= 255) ” &&
  “ (h_4 >= (0 : Int)) ” &&
  “ (retval_2 < (0 : Int)) ” &&
  “ (retval_2 <= (0 : Int)) ” &&
  “ (retval_2 <= (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval > 1) ” &&
  “ (retval = x) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_tree_shape r)
  ** (store_tree_shape l_3)
  ** (store_non_empty_tree r_3)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) (x_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (retval_2 = x_2)) (PreH4 : (l ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (h_3 <= 255)) (PreH10 : (h_3 >= (0 : Int))) (PreH11 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH12 : (r ≠ (0 : Int))) (PreH13 : (tr = (make_tree (tr1) (tr2)))) (PreH14 : (l ≠ (0 : Int))) (PreH15 : (retval > 1)) (PreH16 : (retval = x)) (PreH17 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2_2)
  ** (store_tree l_2 tr1_2)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree, EX h_5 : Int, EX tr1_3 : tree, EX tr2_3 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h_4 <= 255) ” &&
  “ (h_4 >= (0 : Int)) ” &&
  “ (h_5 <= 255) ” &&
  “ (h_5 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1_3) (tr2_3))) ” &&
  “ (l_3 ≠ (0 : Int)) ” &&
  “ (retval_2 < (0 : Int)) ” &&
  “ (retval_2 <= (0 : Int)) ” &&
  “ (retval_2 = x_2) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval > 1) ” &&
  “ (retval = x) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (single_tree_node l k_3 v_3 h_4 l_3 r_3)
  ** (store_tree_shape r)
  ** (store_tree_shape l_3)
  ** (store_non_empty_tree r_3)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) ,
forall (PreH1 : (retval < (-1))) (PreH2 : (retval <= 1)) (PreH3 : (retval <= (0 : Int))) (PreH4 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_non_empty_tree r)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr : tree, EX tr_2 : tree, EX k_2 : Int, EX v_2 : Int, EX h_2 : Int, EX l_2 : Int, EX r_2 : Int, EX tr1 : tree, EX tr2 : tree,
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (retval < (-1)) ” &&
  “ (retval <= 1) ” &&
  “ (retval <= (0 : Int)) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  ((&(((p_v) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((p_v) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((p_v) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((p_v) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((p_v) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree l tr)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH6 : (r ≠ (0 : Int))) (PreH7 : (retval < (-1))) (PreH8 : (retval <= 1)) (PreH9 : (retval <= (0 : Int))) (PreH10 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** (store_tree l tr)
  ** ((p) # Ptr |-> (p_v))
|--
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (retval < (-1)) ” &&
  “ (retval <= 1) ” &&
  “ (retval <= (0 : Int)) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (store_tree_shape r)
  ** ((&(((p_v) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((p_v) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((p_v) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((p_v) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((p_v) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** (store_tree l tr)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) ,
forall (PreH1 : (retval < (-1))) (PreH2 : (retval <= 1)) (PreH3 : (retval = x)) (PreH4 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_non_empty_tree l)
  ** (store_non_empty_tree r)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr : tree, EX k_2 : Int, EX v_2 : Int, EX h_2 : Int, EX l_2 : Int, EX r_2 : Int, EX tr1 : tree, EX tr2 : tree, EX tr_2 : tree, EX k_3 : Int, EX v_3 : Int, EX h_3 : Int, EX l_3 : Int, EX r_3 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval < (-1)) ” &&
  “ (retval <= 1) ” &&
  “ (retval = x) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  ((&(((p_v) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((p_v) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((p_v) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((p_v) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((p_v) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** ((&(((r) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_3))
  ** ((&(((r) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_3))
  ** ((&(((r) # struct "tree") ->ₛ "height")) # UChar |-> (h_3))
  ** ((&(((r) # struct "tree") ->ₛ "value")) # Int |-> (v_3))
  ** ((&(((r) # struct "tree") ->ₛ "key")) # Int |-> (k_3))
  ** (store_tree r_3 tr2_2)
  ** (store_tree l_3 tr1_2)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (k_3 : Int) (v_3 : Int) (h_3 : Int) (l_3 : Int) (r_3 : Int) (tr1_2 : tree) (tr2_2 : tree) ,
forall (PreH1 : (h <= 255)) (PreH2 : (h >= (0 : Int))) (PreH3 : (h_2 <= 255)) (PreH4 : (h_2 >= (0 : Int))) (PreH5 : (h_3 <= 255)) (PreH6 : (h_3 >= (0 : Int))) (PreH7 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH8 : (r ≠ (0 : Int))) (PreH9 : (tr = (make_tree (tr1) (tr2)))) (PreH10 : (l ≠ (0 : Int))) (PreH11 : (retval < (-1))) (PreH12 : (retval <= 1)) (PreH13 : (retval = x)) (PreH14 : (p_v ≠ (0 : Int))) ,
  (single_tree_node r k_3 v_3 h_3 l_3 r_3)
  ** (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (store_tree r_3 tr2_2)
  ** (store_tree l_3 tr1_2)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval < (-1)) ” &&
  “ (retval <= 1) ” &&
  “ (retval = x) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (store_tree_shape r)
  ** ((&(((p_v) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((p_v) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((p_v) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((p_v) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((p_v) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((l) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r_2))
  ** ((&(((l) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l_2))
  ** ((&(((l) # struct "tree") ->ₛ "height")) # UChar |-> (h_2))
  ** ((&(((l) # struct "tree") ->ₛ "value")) # Int |-> (v_2))
  ** ((&(((l) # struct "tree") ->ₛ "key")) # Int |-> (k_2))
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (r ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (r ≠ (0 : Int))) (PreH10 : (retval < (-1))) (PreH11 : (retval <= 1)) (PreH12 : (retval <= (0 : Int))) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_tree_shape l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree l tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree, EX tr_4 : tree, EX h_4 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (h_4 <= 255) ” &&
  “ (h_4 >= (0 : Int)) ” &&
  “ (tr_4 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r_2 ≠ (0 : Int)) ” &&
  “ (retval_2 < (0 : Int)) ” &&
  “ (retval_2 <= (0 : Int)) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (retval < (-1)) ” &&
  “ (retval <= 1) ” &&
  “ (retval <= (0 : Int)) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_non_empty_tree r)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (x : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 = x)) (PreH3 : (r ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH9 : (r ≠ (0 : Int))) (PreH10 : (retval < (-1))) (PreH11 : (retval <= 1)) (PreH12 : (retval <= (0 : Int))) (PreH13 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree l tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree, EX h_4 : Int, EX tr1_2 : tree, EX tr2_2 : tree, EX tr_4 : tree, EX h_5 : Int, EX tr1_3 : tree, EX tr2_3 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (h_4 <= 255) ” &&
  “ (h_4 >= (0 : Int)) ” &&
  “ (h_5 <= 255) ” &&
  “ (h_5 >= (0 : Int)) ” &&
  “ (tr_4 = (make_tree (tr1_3) (tr2_3))) ” &&
  “ (r_2 ≠ (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (l_2 ≠ (0 : Int)) ” &&
  “ (retval_2 < (0 : Int)) ” &&
  “ (retval_2 = x) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (retval < (-1)) ” &&
  “ (retval <= 1) ” &&
  “ (retval <= (0 : Int)) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_non_empty_tree r)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 <= (0 : Int))) (PreH3 : (r ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval < (-1))) (PreH15 : (retval <= 1)) (PreH16 : (retval = x)) (PreH17 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_tree_shape l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree, EX tr_4 : tree, EX h_5 : Int, EX tr1_3 : tree, EX tr2_3 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (h_4 <= 255) ” &&
  “ (h_4 >= (0 : Int)) ” &&
  “ (h_5 <= 255) ” &&
  “ (h_5 >= (0 : Int)) ” &&
  “ (tr_4 = (make_tree (tr1_3) (tr2_3))) ” &&
  “ (r_3 ≠ (0 : Int)) ” &&
  “ (retval_2 < (0 : Int)) ” &&
  “ (retval_2 <= (0 : Int)) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval < (-1)) ” &&
  “ (retval <= 1) ” &&
  “ (retval = x) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_non_empty_tree r)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) (x_2 : Int) ,
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval_2 = x_2)) (PreH3 : (r ≠ (0 : Int))) (PreH4 : (h <= 255)) (PreH5 : (h >= (0 : Int))) (PreH6 : (h_2 <= 255)) (PreH7 : (h_2 >= (0 : Int))) (PreH8 : (h_3 <= 255)) (PreH9 : (h_3 >= (0 : Int))) (PreH10 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH11 : (r ≠ (0 : Int))) (PreH12 : (tr = (make_tree (tr1) (tr2)))) (PreH13 : (l ≠ (0 : Int))) (PreH14 : (retval < (-1))) (PreH15 : (retval <= 1)) (PreH16 : (retval = x)) (PreH17 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree, EX h_5 : Int, EX tr1_3 : tree, EX tr2_3 : tree, EX tr_4 : tree, EX h_6 : Int, EX tr1_4 : tree, EX tr2_4 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (h_4 <= 255) ” &&
  “ (h_4 >= (0 : Int)) ” &&
  “ (h_5 <= 255) ” &&
  “ (h_5 >= (0 : Int)) ” &&
  “ (h_6 <= 255) ” &&
  “ (h_6 >= (0 : Int)) ” &&
  “ (tr_4 = (make_tree (tr1_4) (tr2_4))) ” &&
  “ (r_3 ≠ (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1_3) (tr2_3))) ” &&
  “ (l_3 ≠ (0 : Int)) ” &&
  “ (retval_2 < (0 : Int)) ” &&
  “ (retval_2 = x_2) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval < (-1)) ” &&
  “ (retval <= 1) ” &&
  “ (retval = x) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (store_tree_shape l)
  ** (store_non_empty_tree r)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 >= (0 : Int))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (retval < (-1))) (PreH12 : (retval <= 1)) (PreH13 : (retval <= (0 : Int))) (PreH14 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_tree_shape r_2)
  ** (store_tree l tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (retval_2 > (0 : Int)) ” &&
  “ (retval_2 >= (0 : Int)) ” &&
  “ (retval_2 >= (0 : Int)) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (retval < (-1)) ” &&
  “ (retval <= 1) ” &&
  “ (retval <= (0 : Int)) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_tree_shape l)
  ** (store_non_empty_tree l_2)
  ** (store_tree_shape r_2)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr : tree) (tr_2 : tree) (h_2 : Int) (tr1 : tree) (tr2 : tree) (retval_2 : Int) (k_2 : Int) (v_2 : Int) (h_3 : Int) (l_2 : Int) (r_2 : Int) (x : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 = x)) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (tr_2 = (make_tree (tr1) (tr2)))) (PreH10 : (r ≠ (0 : Int))) (PreH11 : (retval < (-1))) (PreH12 : (retval <= 1)) (PreH13 : (retval <= (0 : Int))) (PreH14 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_non_empty_tree l_2)
  ** (store_non_empty_tree r_2)
  ** (store_tree l tr)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree, EX h_4 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (h_4 <= 255) ” &&
  “ (h_4 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r_2 ≠ (0 : Int)) ” &&
  “ (retval_2 > (0 : Int)) ” &&
  “ (retval_2 >= (0 : Int)) ” &&
  “ (retval_2 = x) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1) (tr2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (retval < (-1)) ” &&
  “ (retval <= 1) ” &&
  “ (retval <= (0 : Int)) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_2 v_2 h_3 l_2 r_2)
  ** (store_tree_shape l)
  ** (store_non_empty_tree l_2)
  ** (store_tree_shape r_2)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 >= (0 : Int))) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (h_3 <= 255)) (PreH10 : (h_3 >= (0 : Int))) (PreH11 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH12 : (r ≠ (0 : Int))) (PreH13 : (tr = (make_tree (tr1) (tr2)))) (PreH14 : (l ≠ (0 : Int))) (PreH15 : (retval < (-1))) (PreH16 : (retval <= 1)) (PreH17 : (retval = x)) (PreH18 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_tree_shape r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h_4 <= 255) ” &&
  “ (h_4 >= (0 : Int)) ” &&
  “ (retval_2 > (0 : Int)) ” &&
  “ (retval_2 >= (0 : Int)) ” &&
  “ (retval_2 >= (0 : Int)) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval < (-1)) ” &&
  “ (retval <= 1) ” &&
  “ (retval = x) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_tree_shape l)
  ** (store_non_empty_tree l_3)
  ** (store_tree_shape r_3)
  ** ((p) # Ptr |-> (p_v))

noncomputable def balance_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) (retval : Int) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (x : Int) (tr : tree) (k_2 : Int) (v_2 : Int) (h_2 : Int) (l_2 : Int) (r_2 : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (h_3 : Int) (tr1_2 : tree) (tr2_2 : tree) (retval_2 : Int) (k_3 : Int) (v_3 : Int) (h_4 : Int) (l_3 : Int) (r_3 : Int) (x_2 : Int) ,
forall (PreH1 : (retval_2 > (0 : Int))) (PreH2 : (retval_2 >= (0 : Int))) (PreH3 : (retval_2 = x_2)) (PreH4 : (r ≠ (0 : Int))) (PreH5 : (h <= 255)) (PreH6 : (h >= (0 : Int))) (PreH7 : (h_2 <= 255)) (PreH8 : (h_2 >= (0 : Int))) (PreH9 : (h_3 <= 255)) (PreH10 : (h_3 >= (0 : Int))) (PreH11 : (tr_2 = (make_tree (tr1_2) (tr2_2)))) (PreH12 : (r ≠ (0 : Int))) (PreH13 : (tr = (make_tree (tr1) (tr2)))) (PreH14 : (l ≠ (0 : Int))) (PreH15 : (retval < (-1))) (PreH16 : (retval <= 1)) (PreH17 : (retval = x)) (PreH18 : (p_v ≠ (0 : Int))) ,
  (single_tree_node l k_2 v_2 h_2 l_2 r_2)
  ** (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_non_empty_tree l_3)
  ** (store_non_empty_tree r_3)
  ** (store_tree r_2 tr2)
  ** (store_tree l_2 tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree, EX h_5 : Int, EX tr1_3 : tree, EX tr2_3 : tree,
  “ (p_v ≠ (0 : Int)) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h_4 <= 255) ” &&
  “ (h_4 >= (0 : Int)) ” &&
  “ (h_5 <= 255) ” &&
  “ (h_5 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1_3) (tr2_3))) ” &&
  “ (r_3 ≠ (0 : Int)) ” &&
  “ (retval_2 > (0 : Int)) ” &&
  “ (retval_2 >= (0 : Int)) ” &&
  “ (retval_2 = x_2) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (h_3 <= 255) ” &&
  “ (h_3 >= (0 : Int)) ” &&
  “ (tr_2 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (r ≠ (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (l ≠ (0 : Int)) ” &&
  “ (retval < (-1)) ” &&
  “ (retval <= 1) ” &&
  “ (retval = x) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (single_tree_node p_v k v h l r)
  ** (single_tree_node r k_3 v_3 h_4 l_3 r_3)
  ** (store_tree_shape l)
  ** (store_non_empty_tree l_3)
  ** (store_tree_shape r_3)
  ** ((p) # Ptr |-> (p_v))

noncomputable def insert_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (value : Int) (p_v : Int) ,
  ((( &( "root" ) )) # Ptr |-> (p_v))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "key" ) )) # Int |-> (key))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((p) # Ptr |-> (p_v))
  ** (store_tree_shape p_v)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (value : Int) (p_v : Int) (tr : tree) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (tr = empty)) (PreH3 : (p_v = (0 : Int))) ,
  ((&(((retval) # struct "tree") ->ₛ "key")) # Int |-> (key))
  ** ((&(((retval) # struct "tree") ->ₛ "height")) # UChar |->_)
  ** ((&(((retval) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((retval) # struct "tree") ->ₛ "lchild")) # Ptr |->_)
  ** ((&(((retval) # struct "tree") ->ₛ "rchild")) # Ptr |->_)
  ** ((( &( "root" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "key" ) )) # Int |-> (key))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (value : Int) (p_v : Int) (tr : tree) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (tr = empty)) (PreH3 : (p_v = (0 : Int))) ,
  ((&(((retval) # struct "tree") ->ₛ "key")) # Int |-> (key))
  ** ((&(((retval) # struct "tree") ->ₛ "height")) # UChar |->_)
  ** ((&(((retval) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((retval) # struct "tree") ->ₛ "lchild")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "tree") ->ₛ "rchild")) # Ptr |->_)
  ** ((( &( "root" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "key" ) )) # Int |-> (key))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((p) # Ptr |-> (p_v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (value : Int) (p_v : Int) (tr : tree) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (tr = empty)) (PreH3 : (p_v = (0 : Int))) ,
  ((&(((retval) # struct "tree") ->ₛ "key")) # Int |-> (key))
  ** ((&(((retval) # struct "tree") ->ₛ "height")) # UChar |->_)
  ** ((&(((retval) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((retval) # struct "tree") ->ₛ "lchild")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "tree") ->ₛ "rchild")) # Ptr |-> ((0 : Int)))
  ** ((( &( "root" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "key" ) )) # Int |-> (key))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((p) # Ptr |-> (p_v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def insert_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (p_v : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (key <= k)) (PreH2 : (key >= k)) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (tr = (make_tree (tr1) (tr2)))) (PreH6 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree r tr2)
  ** (store_tree l tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def insert_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (value : Int) (p_v : Int) (tr : tree) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (tr = empty)) (PreH3 : (p_v = (0 : Int))) ,
  ((&(((retval) # struct "tree") ->ₛ "key")) # Int |-> (key))
  ** ((&(((retval) # struct "tree") ->ₛ "height")) # UChar |-> (1))
  ** ((&(((retval) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((retval) # struct "tree") ->ₛ "lchild")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "tree") ->ₛ "rchild")) # Ptr |-> ((0 : Int)))
  ** ((p) # Ptr |-> (retval))
|--
  EX p_v_2 : Int,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)

noncomputable def insert_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (p_v : Int) (tr : tree) (k : Int) (h : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (tr_3 : tree) (h_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (p_v_2 : Int) ,
forall (PreH1 : (h_2 <= 255)) (PreH2 : (h_2 >= (0 : Int))) (PreH3 : (tr_3 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (p_v ≠ (0 : Int))) (PreH5 : (key < k)) (PreH6 : (h <= 255)) (PreH7 : (h >= (0 : Int))) (PreH8 : (tr = (make_tree (tr1) (tr2)))) (PreH9 : (p_v ≠ (0 : Int))) ,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)
|--
  EX p_v_3 : Int,
  ((p) # Ptr |-> (p_v_3))
  ** (store_tree_shape p_v_3)

noncomputable def insert_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (p_v : Int) (tr : tree) (k : Int) (h : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) (tr_3 : tree) (h_2 : Int) (tr1_2 : tree) (tr2_2 : tree) (p_v_2 : Int) ,
forall (PreH1 : (h_2 <= 255)) (PreH2 : (h_2 >= (0 : Int))) (PreH3 : (tr_3 = (make_tree (tr1_2) (tr2_2)))) (PreH4 : (p_v ≠ (0 : Int))) (PreH5 : (key > k)) (PreH6 : (key >= k)) (PreH7 : (h <= 255)) (PreH8 : (h >= (0 : Int))) (PreH9 : (tr = (make_tree (tr1) (tr2)))) (PreH10 : (p_v ≠ (0 : Int))) ,
  ((p) # Ptr |-> (p_v_2))
  ** (store_tree_shape p_v_2)
|--
  EX p_v_3 : Int,
  ((p) # Ptr |-> (p_v_3))
  ** (store_tree_shape p_v_3)

noncomputable def insert_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) ,
forall (PreH1 : (p_v = (0 : Int))) ,
  ((p) # Ptr |-> (p_v))
  ** (store_tree_shape p_v)
|--
  EX tr : tree,
  “ (tr = empty) ” &&
  “ (p_v = (0 : Int)) ”
  &&  ((p) # Ptr |-> (p_v))

noncomputable def insert_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (p_v : Int) ,
forall (PreH1 : (p_v ≠ (0 : Int))) ,
  ((p) # Ptr |-> (p_v))
  ** (store_tree_shape p_v)
|--
  EX tr : tree, EX k : Int, EX v : Int, EX h : Int, EX l : Int, EX r : Int, EX tr1 : tree, EX tr2 : tree,
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  ((&(((p_v) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((p_v) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((p_v) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((p_v) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((p_v) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** (store_tree r tr2)
  ** (store_tree l tr1)
  ** ((p) # Ptr |-> (p_v))

noncomputable def insert_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (p_v : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (key < k)) (PreH2 : (h <= 255)) (PreH3 : (h >= (0 : Int))) (PreH4 : (tr = (make_tree (tr1) (tr2)))) (PreH5 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree r tr2)
  ** (store_tree l tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  “ (key < k) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  ((&(((p_v) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** (store_tree_shape l)
  ** ((&(((p_v) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((p_v) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((p_v) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((p_v) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** (store_tree r tr2)
  ** ((p) # Ptr |-> (p_v))

noncomputable def insert_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (p_v : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (key >= k)) (PreH2 : (h <= 255)) (PreH3 : (h >= (0 : Int))) (PreH4 : (tr = (make_tree (tr1) (tr2)))) (PreH5 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree r tr2)
  ** (store_tree l tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  “ (key >= k) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  ((&(((p_v) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((p_v) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** ((&(((p_v) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((p_v) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((p_v) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** (store_tree r tr2)
  ** (store_tree l tr1)
  ** ((p) # Ptr |-> (p_v))

noncomputable def insert_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (p_v : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (r : Int) (tr1 : tree) (tr2 : tree) ,
forall (PreH1 : (key > k)) (PreH2 : (key >= k)) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (tr = (make_tree (tr1) (tr2)))) (PreH6 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l r)
  ** (store_tree r tr2)
  ** (store_tree l tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  “ (key > k) ” &&
  “ (key >= k) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  ((&(((p_v) # struct "tree") ->ₛ "rchild")) # Ptr |-> (r))
  ** (store_tree_shape r)
  ** ((&(((p_v) # struct "tree") ->ₛ "lchild")) # Ptr |-> (l))
  ** ((&(((p_v) # struct "tree") ->ₛ "height")) # UChar |-> (h))
  ** ((&(((p_v) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((&(((p_v) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** (store_tree l tr1)
  ** ((p) # Ptr |-> (p_v))

noncomputable def insert_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (p_v : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (r : Int) (tr1 : tree) (tr2 : tree) (p_v_2 : Int) ,
forall (PreH1 : (key < k)) (PreH2 : (h <= 255)) (PreH3 : (h >= (0 : Int))) (PreH4 : (tr = (make_tree (tr1) (tr2)))) (PreH5 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h p_v_2 r)
  ** (store_tree_shape p_v_2)
  ** (store_tree r tr2)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_2 : tree,
  “ (key < k) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (store_non_empty_tree p_v)
  ** ((p) # Ptr |-> (p_v))

noncomputable def insert_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (p_v : Int) (tr : tree) (k : Int) (v : Int) (h : Int) (l : Int) (tr1 : tree) (tr2 : tree) (p_v_2 : Int) ,
forall (PreH1 : (key > k)) (PreH2 : (key >= k)) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (tr = (make_tree (tr1) (tr2)))) (PreH6 : (p_v ≠ (0 : Int))) ,
  (single_tree_node p_v k v h l p_v_2)
  ** (store_tree_shape p_v_2)
  ** (store_tree l tr1)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_2 : tree,
  “ (key > k) ” &&
  “ (key >= k) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  (store_non_empty_tree p_v)
  ** ((p) # Ptr |-> (p_v))

noncomputable def insert_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (p_v : Int) (tr : tree) (k : Int) (h : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) ,
forall (PreH1 : (key < k)) (PreH2 : (h <= 255)) (PreH3 : (h >= (0 : Int))) (PreH4 : (tr = (make_tree (tr1) (tr2)))) (PreH5 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree p_v)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree, EX h_2 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (p_v ≠ (0 : Int)) ” &&
  “ (key < k) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  ((p) # Ptr |-> (p_v))
  ** (store_tree_shape p_v)

noncomputable def insert_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (key : Int) (p_v : Int) (tr : tree) (k : Int) (h : Int) (tr1 : tree) (tr2 : tree) (tr_2 : tree) ,
forall (PreH1 : (key > k)) (PreH2 : (key >= k)) (PreH3 : (h <= 255)) (PreH4 : (h >= (0 : Int))) (PreH5 : (tr = (make_tree (tr1) (tr2)))) (PreH6 : (p_v ≠ (0 : Int))) ,
  (store_non_empty_tree p_v)
  ** ((p) # Ptr |-> (p_v))
|--
  EX tr_3 : tree, EX h_2 : Int, EX tr1_2 : tree, EX tr2_2 : tree,
  “ (h_2 <= 255) ” &&
  “ (h_2 >= (0 : Int)) ” &&
  “ (tr_3 = (make_tree (tr1_2) (tr2_2))) ” &&
  “ (p_v ≠ (0 : Int)) ” &&
  “ (key > k) ” &&
  “ (key >= k) ” &&
  “ (h <= 255) ” &&
  “ (h >= (0 : Int)) ” &&
  “ (tr = (make_tree (tr1) (tr2))) ” &&
  “ (p_v ≠ (0 : Int)) ”
  &&  ((p) # Ptr |-> (p_v))
  ** (store_tree_shape p_v)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_update_height_safety_wit_1 : update_height_safety_wit_1 (programVariables := programVariables)
  proof_of_update_height_safety_wit_2 : update_height_safety_wit_2 (programVariables := programVariables)
  proof_of_update_height_safety_wit_3 : update_height_safety_wit_3 (programVariables := programVariables)
  proof_of_update_height_safety_wit_4 : update_height_safety_wit_4 (programVariables := programVariables)
  proof_of_update_height_safety_wit_5 : update_height_safety_wit_5 (programVariables := programVariables)
  proof_of_update_height_safety_wit_6 : update_height_safety_wit_6 (programVariables := programVariables)
  proof_of_update_height_safety_wit_7 : update_height_safety_wit_7 (programVariables := programVariables)
  proof_of_update_height_safety_wit_8 : update_height_safety_wit_8 (programVariables := programVariables)
  proof_of_update_height_safety_wit_9 : update_height_safety_wit_9 (programVariables := programVariables)
  proof_of_update_height_safety_wit_10 : update_height_safety_wit_10 (programVariables := programVariables)
  proof_of_update_height_safety_wit_11 : update_height_safety_wit_11 (programVariables := programVariables)
  proof_of_update_height_safety_wit_12 : update_height_safety_wit_12 (programVariables := programVariables)
  proof_of_update_height_safety_wit_13 : update_height_safety_wit_13 (programVariables := programVariables)
  proof_of_update_height_safety_wit_14 : update_height_safety_wit_14 (programVariables := programVariables)
  proof_of_update_height_safety_wit_15 : update_height_safety_wit_15 (programVariables := programVariables)
  proof_of_update_height_safety_wit_16 : update_height_safety_wit_16 (programVariables := programVariables)
  proof_of_update_height_safety_wit_17 : update_height_safety_wit_17 (programVariables := programVariables)
  proof_of_update_height_safety_wit_18 : update_height_safety_wit_18 (programVariables := programVariables)
  proof_of_update_height_return_wit_1 : update_height_return_wit_1 (programVariables := programVariables)
  proof_of_update_height_return_wit_2 : update_height_return_wit_2 (programVariables := programVariables)
  proof_of_update_height_return_wit_3 : update_height_return_wit_3 (programVariables := programVariables)
  proof_of_update_height_return_wit_4 : update_height_return_wit_4 (programVariables := programVariables)
  proof_of_update_height_return_wit_5 : update_height_return_wit_5 (programVariables := programVariables)
  proof_of_update_height_return_wit_6 : update_height_return_wit_6 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_1 : update_height_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_2 : update_height_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_3 : update_height_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_4 : update_height_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_5 : update_height_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_6 : update_height_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_7 : update_height_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_8 : update_height_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_9 : update_height_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_10 : update_height_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_11 : update_height_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_12 : update_height_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_13 : update_height_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_14 : update_height_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_update_height_partial_solve_wit_15 : update_height_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_rotateR_return_wit_1 : rotateR_return_wit_1 (programVariables := programVariables)
  proof_of_rotateR_partial_solve_wit_1 : rotateR_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_rotateR_partial_solve_wit_2 : rotateR_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_rotateR_partial_solve_wit_3 : rotateR_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_rotateR_partial_solve_wit_4 : rotateR_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_rotateR_partial_solve_wit_5 : rotateR_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_rotateR_partial_solve_wit_6 : rotateR_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_rotateL_return_wit_1 : rotateL_return_wit_1 (programVariables := programVariables)
  proof_of_rotateL_partial_solve_wit_1 : rotateL_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_rotateL_partial_solve_wit_2 : rotateL_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_rotateL_partial_solve_wit_3 : rotateL_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_rotateL_partial_solve_wit_4 : rotateL_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_rotateL_partial_solve_wit_5 : rotateL_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_rotateL_partial_solve_wit_6 : rotateL_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_rotateRL_return_wit_1 : rotateRL_return_wit_1 (programVariables := programVariables)
  proof_of_rotateRL_partial_solve_wit_1 : rotateRL_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_rotateRL_partial_solve_wit_2 : rotateRL_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_rotateRL_partial_solve_wit_3 : rotateRL_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_rotateRL_partial_solve_wit_4 : rotateRL_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_rotateLR_return_wit_1 : rotateLR_return_wit_1 (programVariables := programVariables)
  proof_of_rotateLR_partial_solve_wit_1 : rotateLR_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_rotateLR_partial_solve_wit_2 : rotateLR_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_rotateLR_partial_solve_wit_3 : rotateLR_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_rotateLR_partial_solve_wit_4 : rotateLR_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_balance_factor_safety_wit_1 : balance_factor_safety_wit_1 (programVariables := programVariables)
  proof_of_balance_factor_safety_wit_2 : balance_factor_safety_wit_2 (programVariables := programVariables)
  proof_of_balance_factor_safety_wit_3 : balance_factor_safety_wit_3 (programVariables := programVariables)
  proof_of_balance_factor_safety_wit_4 : balance_factor_safety_wit_4 (programVariables := programVariables)
  proof_of_balance_factor_safety_wit_5 : balance_factor_safety_wit_5 (programVariables := programVariables)
  proof_of_balance_factor_safety_wit_6 : balance_factor_safety_wit_6 (programVariables := programVariables)
  proof_of_balance_factor_safety_wit_7 : balance_factor_safety_wit_7 (programVariables := programVariables)
  proof_of_balance_factor_safety_wit_8 : balance_factor_safety_wit_8 (programVariables := programVariables)
  proof_of_balance_factor_safety_wit_9 : balance_factor_safety_wit_9 (programVariables := programVariables)
  proof_of_balance_factor_safety_wit_10 : balance_factor_safety_wit_10 (programVariables := programVariables)
  proof_of_balance_factor_safety_wit_11 : balance_factor_safety_wit_11 (programVariables := programVariables)
  proof_of_balance_factor_return_wit_1 : balance_factor_return_wit_1 (programVariables := programVariables)
  proof_of_balance_factor_return_wit_2 : balance_factor_return_wit_2 (programVariables := programVariables)
  proof_of_balance_factor_return_wit_3 : balance_factor_return_wit_3 (programVariables := programVariables)
  proof_of_balance_factor_return_wit_4 : balance_factor_return_wit_4 (programVariables := programVariables)
  proof_of_balance_factor_return_wit_5 : balance_factor_return_wit_5 (programVariables := programVariables)
  proof_of_balance_factor_partial_solve_wit_1 : balance_factor_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_balance_factor_partial_solve_wit_2 : balance_factor_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_balance_factor_partial_solve_wit_3 : balance_factor_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_balance_factor_partial_solve_wit_4 : balance_factor_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_balance_factor_partial_solve_wit_5 : balance_factor_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_balance_factor_partial_solve_wit_6 : balance_factor_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_balance_factor_partial_solve_wit_7 : balance_factor_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_balance_factor_partial_solve_wit_8 : balance_factor_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_balance_factor_partial_solve_wit_9 : balance_factor_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_balance_safety_wit_1 : balance_safety_wit_1 (programVariables := programVariables)
  proof_of_balance_safety_wit_2 : balance_safety_wit_2 (programVariables := programVariables)
  proof_of_balance_safety_wit_3 : balance_safety_wit_3 (programVariables := programVariables)
  proof_of_balance_safety_wit_4 : balance_safety_wit_4 (programVariables := programVariables)
  proof_of_balance_safety_wit_5 : balance_safety_wit_5 (programVariables := programVariables)
  proof_of_balance_safety_wit_6 : balance_safety_wit_6 (programVariables := programVariables)
  proof_of_balance_safety_wit_7 : balance_safety_wit_7 (programVariables := programVariables)
  proof_of_balance_safety_wit_8 : balance_safety_wit_8 (programVariables := programVariables)
  proof_of_balance_safety_wit_9 : balance_safety_wit_9 (programVariables := programVariables)
  proof_of_balance_safety_wit_10 : balance_safety_wit_10 (programVariables := programVariables)
  proof_of_balance_safety_wit_11 : balance_safety_wit_11 (programVariables := programVariables)
  proof_of_balance_safety_wit_12 : balance_safety_wit_12 (programVariables := programVariables)
  proof_of_balance_safety_wit_13 : balance_safety_wit_13 (programVariables := programVariables)
  proof_of_balance_safety_wit_14 : balance_safety_wit_14 (programVariables := programVariables)
  proof_of_balance_safety_wit_15 : balance_safety_wit_15 (programVariables := programVariables)
  proof_of_balance_safety_wit_16 : balance_safety_wit_16 (programVariables := programVariables)
  proof_of_balance_safety_wit_17 : balance_safety_wit_17 (programVariables := programVariables)
  proof_of_balance_safety_wit_18 : balance_safety_wit_18 (programVariables := programVariables)
  proof_of_balance_safety_wit_19 : balance_safety_wit_19 (programVariables := programVariables)
  proof_of_balance_safety_wit_20 : balance_safety_wit_20 (programVariables := programVariables)
  proof_of_balance_safety_wit_21 : balance_safety_wit_21 (programVariables := programVariables)
  proof_of_balance_safety_wit_22 : balance_safety_wit_22 (programVariables := programVariables)
  proof_of_balance_safety_wit_23 : balance_safety_wit_23 (programVariables := programVariables)
  proof_of_balance_safety_wit_24 : balance_safety_wit_24 (programVariables := programVariables)
  proof_of_balance_safety_wit_25 : balance_safety_wit_25 (programVariables := programVariables)
  proof_of_balance_safety_wit_26 : balance_safety_wit_26 (programVariables := programVariables)
  proof_of_balance_safety_wit_27 : balance_safety_wit_27 (programVariables := programVariables)
  proof_of_balance_safety_wit_28 : balance_safety_wit_28 (programVariables := programVariables)
  proof_of_balance_safety_wit_29 : balance_safety_wit_29 (programVariables := programVariables)
  proof_of_balance_safety_wit_30 : balance_safety_wit_30 (programVariables := programVariables)
  proof_of_balance_safety_wit_31 : balance_safety_wit_31 (programVariables := programVariables)
  proof_of_balance_safety_wit_32 : balance_safety_wit_32 (programVariables := programVariables)
  proof_of_balance_safety_wit_33 : balance_safety_wit_33 (programVariables := programVariables)
  proof_of_balance_safety_wit_34 : balance_safety_wit_34 (programVariables := programVariables)
  proof_of_balance_safety_wit_35 : balance_safety_wit_35 (programVariables := programVariables)
  proof_of_balance_safety_wit_36 : balance_safety_wit_36 (programVariables := programVariables)
  proof_of_balance_safety_wit_37 : balance_safety_wit_37 (programVariables := programVariables)
  proof_of_balance_safety_wit_38 : balance_safety_wit_38 (programVariables := programVariables)
  proof_of_balance_safety_wit_39 : balance_safety_wit_39 (programVariables := programVariables)
  proof_of_balance_safety_wit_40 : balance_safety_wit_40 (programVariables := programVariables)
  proof_of_balance_safety_wit_41 : balance_safety_wit_41 (programVariables := programVariables)
  proof_of_balance_safety_wit_42 : balance_safety_wit_42 (programVariables := programVariables)
  proof_of_balance_safety_wit_43 : balance_safety_wit_43 (programVariables := programVariables)
  proof_of_balance_safety_wit_44 : balance_safety_wit_44 (programVariables := programVariables)
  proof_of_balance_safety_wit_45 : balance_safety_wit_45 (programVariables := programVariables)
  proof_of_balance_safety_wit_46 : balance_safety_wit_46 (programVariables := programVariables)
  proof_of_balance_safety_wit_47 : balance_safety_wit_47 (programVariables := programVariables)
  proof_of_balance_safety_wit_48 : balance_safety_wit_48 (programVariables := programVariables)
  proof_of_balance_safety_wit_49 : balance_safety_wit_49 (programVariables := programVariables)
  proof_of_balance_safety_wit_50 : balance_safety_wit_50 (programVariables := programVariables)
  proof_of_balance_safety_wit_51 : balance_safety_wit_51 (programVariables := programVariables)
  proof_of_balance_safety_wit_52 : balance_safety_wit_52 (programVariables := programVariables)
  proof_of_balance_safety_wit_53 : balance_safety_wit_53 (programVariables := programVariables)
  proof_of_balance_safety_wit_54 : balance_safety_wit_54 (programVariables := programVariables)
  proof_of_balance_safety_wit_55 : balance_safety_wit_55 (programVariables := programVariables)
  proof_of_balance_safety_wit_56 : balance_safety_wit_56 (programVariables := programVariables)
  proof_of_balance_safety_wit_57 : balance_safety_wit_57 (programVariables := programVariables)
  proof_of_balance_safety_wit_58 : balance_safety_wit_58 (programVariables := programVariables)
  proof_of_balance_safety_wit_59 : balance_safety_wit_59 (programVariables := programVariables)
  proof_of_balance_safety_wit_60 : balance_safety_wit_60 (programVariables := programVariables)
  proof_of_balance_safety_wit_61 : balance_safety_wit_61 (programVariables := programVariables)
  proof_of_balance_safety_wit_62 : balance_safety_wit_62 (programVariables := programVariables)
  proof_of_balance_safety_wit_63 : balance_safety_wit_63 (programVariables := programVariables)
  proof_of_balance_safety_wit_64 : balance_safety_wit_64 (programVariables := programVariables)
  proof_of_balance_safety_wit_65 : balance_safety_wit_65 (programVariables := programVariables)
  proof_of_balance_safety_wit_66 : balance_safety_wit_66 (programVariables := programVariables)
  proof_of_balance_return_wit_1 : balance_return_wit_1 (programVariables := programVariables)
  proof_of_balance_return_wit_2 : balance_return_wit_2 (programVariables := programVariables)
  proof_of_balance_return_wit_3 : balance_return_wit_3 (programVariables := programVariables)
  proof_of_balance_return_wit_4 : balance_return_wit_4 (programVariables := programVariables)
  proof_of_balance_return_wit_5 : balance_return_wit_5 (programVariables := programVariables)
  proof_of_balance_return_wit_6 : balance_return_wit_6 (programVariables := programVariables)
  proof_of_balance_return_wit_7 : balance_return_wit_7 (programVariables := programVariables)
  proof_of_balance_return_wit_8 : balance_return_wit_8 (programVariables := programVariables)
  proof_of_balance_return_wit_9 : balance_return_wit_9 (programVariables := programVariables)
  proof_of_balance_return_wit_10 : balance_return_wit_10 (programVariables := programVariables)
  proof_of_balance_return_wit_11 : balance_return_wit_11 (programVariables := programVariables)
  proof_of_balance_return_wit_12 : balance_return_wit_12 (programVariables := programVariables)
  proof_of_balance_return_wit_13 : balance_return_wit_13 (programVariables := programVariables)
  proof_of_balance_return_wit_14 : balance_return_wit_14 (programVariables := programVariables)
  proof_of_balance_return_wit_15 : balance_return_wit_15 (programVariables := programVariables)
  proof_of_balance_return_wit_16 : balance_return_wit_16 (programVariables := programVariables)
  proof_of_balance_return_wit_17 : balance_return_wit_17 (programVariables := programVariables)
  proof_of_balance_return_wit_18 : balance_return_wit_18 (programVariables := programVariables)
  proof_of_balance_return_wit_19 : balance_return_wit_19 (programVariables := programVariables)
  proof_of_balance_return_wit_20 : balance_return_wit_20 (programVariables := programVariables)
  proof_of_balance_return_wit_21 : balance_return_wit_21 (programVariables := programVariables)
  proof_of_balance_return_wit_22 : balance_return_wit_22 (programVariables := programVariables)
  proof_of_balance_return_wit_23 : balance_return_wit_23 (programVariables := programVariables)
  proof_of_balance_return_wit_24 : balance_return_wit_24 (programVariables := programVariables)
  proof_of_balance_return_wit_25 : balance_return_wit_25 (programVariables := programVariables)
  proof_of_balance_return_wit_26 : balance_return_wit_26 (programVariables := programVariables)
  proof_of_balance_return_wit_27 : balance_return_wit_27 (programVariables := programVariables)
  proof_of_balance_return_wit_28 : balance_return_wit_28 (programVariables := programVariables)
  proof_of_balance_return_wit_29 : balance_return_wit_29 (programVariables := programVariables)
  proof_of_balance_return_wit_30 : balance_return_wit_30 (programVariables := programVariables)
  proof_of_balance_return_wit_31 : balance_return_wit_31 (programVariables := programVariables)
  proof_of_balance_return_wit_32 : balance_return_wit_32 (programVariables := programVariables)
  proof_of_balance_return_wit_33 : balance_return_wit_33 (programVariables := programVariables)
  proof_of_balance_return_wit_34 : balance_return_wit_34 (programVariables := programVariables)
  proof_of_balance_return_wit_35 : balance_return_wit_35 (programVariables := programVariables)
  proof_of_balance_return_wit_36 : balance_return_wit_36 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_1 : balance_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_2 : balance_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_3 : balance_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_4 : balance_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_5 : balance_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_6 : balance_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_7 : balance_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_8 : balance_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_9 : balance_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_10 : balance_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_11 : balance_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_12 : balance_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_13 : balance_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_14 : balance_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_15 : balance_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_16 : balance_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_17 : balance_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_18 : balance_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_19 : balance_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_20 : balance_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_21 : balance_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_22 : balance_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_23 : balance_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_24 : balance_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_balance_partial_solve_wit_25 : balance_partial_solve_wit_25 (programVariables := programVariables)
  proof_of_insert_safety_wit_1 : insert_safety_wit_1 (programVariables := programVariables)
  proof_of_insert_safety_wit_2 : insert_safety_wit_2 (programVariables := programVariables)
  proof_of_insert_safety_wit_3 : insert_safety_wit_3 (programVariables := programVariables)
  proof_of_insert_safety_wit_4 : insert_safety_wit_4 (programVariables := programVariables)
  proof_of_insert_return_wit_1 : insert_return_wit_1 (programVariables := programVariables)
  proof_of_insert_return_wit_2 : insert_return_wit_2 (programVariables := programVariables)
  proof_of_insert_return_wit_3 : insert_return_wit_3 (programVariables := programVariables)
  proof_of_insert_return_wit_4 : insert_return_wit_4 (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_1 : insert_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_2 : insert_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_3 : insert_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_4 : insert_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_5 : insert_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_6 : insert_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_7 : insert_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_8 : insert_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_9 : insert_partial_solve_wit_9 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.avl_insert_goal
