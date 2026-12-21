import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program
import SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program_spec
import SimpleC.EE.QCP_demos_LLM.generated.bst_def_h_program
import SimpleC.EE.QCP_demos_LLM.bst_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.bst_insert_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program
open SimpleC.EE.QCP_demos_LLM.generated.bst_def_h_program
open SimpleC.EE.QCP_demos_LLM.Bst
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance bst_insert_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def insert_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) (PreH3 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((( &( "b" ) )) # Ptr |-> (b_2))
  ** (store_ptb b_2 b pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v tr0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def insert_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) (PreH3 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  ((( &( "p" ) )) # Ptr |-> (b_v))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((( &( "b" ) )) # Ptr |-> (b_2))
  ** (store_ptb b_2 b pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v tr0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (b_v = (0 : Int))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  ((&(((retval) # struct "tree") ->ₛ "key")) # Int |-> (x))
  ** ((&(((retval) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((retval) # struct "tree") ->ₛ "left")) # Ptr |->_)
  ** ((&(((retval) # struct "tree") ->ₛ "right")) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((( &( "b" ) )) # Ptr |-> (b_2))
  ** (store_ptb b_2 b pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v tr0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (b_v = (0 : Int))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  ((&(((retval) # struct "tree") ->ₛ "key")) # Int |-> (x))
  ** ((&(((retval) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((retval) # struct "tree") ->ₛ "left")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "tree") ->ₛ "right")) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (retval))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((( &( "b" ) )) # Ptr |-> (b_2))
  ** (store_ptb b_2 b pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v tr0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (value : Int) (b_v : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) ,
  ((b) # Ptr |-> (b_v))
  ** (store_tree b_v tr)
|--
  EX pt0 : partial_tree, EX tr0 : tree, EX b_v_2 : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb b b pt0)
  ** ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 tr0)
) ∨
(
forall (tr : tree) (x : Int) (value : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) ,
  TT && emp 
|--
  “ ((combine_tree (empty_partial_tree) ((tree_insert (x) (value) (tr)))) = (tree_insert (x) (value) (tr))) ”
  &&  emp
)

noncomputable def insert_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (x : Int) (value : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) ,
  ((combine_tree (empty_partial_tree) ((tree_insert (x) (value) (tr)))) = (tree_insert (x) (value) (tr)))

noncomputable def insert_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v : Int) ,
forall (PreH1 : (b_v ≠ (0 : Int))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) (PreH4 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  (store_ptb b_2 b pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v tr0)
|--
  EX pt0_2 : partial_tree, EX tr0_2 : tree, EX l0 : tree, EX r0 : tree, EX b_v_2 : Int, EX p_key : Int, EX p_value : Int, EX p_left : Int, EX p_right : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ (b_v = b_v_2) ” &&
  “ (b_v ≠ (0 : Int)) ” &&
  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (tr0_2)))) = (tree_insert (x) (value) (tr))) ” &&
  “ (INT_MIN <= p_key) ” &&
  “ (p_key <= INT_MAX) ” &&
  “ (tr0_2 = (make_tree (l0) (p_key) (p_value) (r0))) ”
  &&  ((b_2) # Ptr |-> (b_v_2))
  ** (store_ptb b_2 b pt0_2)
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (p_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (p_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (p_left))
  ** (store_tree p_left l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (p_right))
  ** (store_tree p_right r0)
) ∨
(
forall (tr : tree) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (b_v : Int) ,
forall (PreH1 : (b_v ≠ (0 : Int))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) (PreH4 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  (store_tree b_v tr0)
|--
  EX l0 : tree, EX r0 : tree, EX p_key : Int, EX p_value : Int, EX p_left : Int, EX p_right : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ (b_v ≠ (0 : Int)) ” &&
  “ ((combine_tree (pt0) ((tree_insert (x) (value) ((make_tree (l0) (p_key) (p_value) (r0)))))) = (tree_insert (x) (value) (tr))) ” &&
  “ (INT_MIN <= p_key) ” &&
  “ (p_key <= INT_MAX) ”
  &&  ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (p_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (p_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (p_left))
  ** (store_tree p_left l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (p_right))
  ** (store_tree p_right r0)
)

noncomputable def insert_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (l0 : tree) (r0 : tree) (p : Int) (b_2 : Int) (b_v : Int) (p_key : Int) (p_value : Int) (p_left : Int) (p_right : Int) ,
forall (PreH1 : (x < p_key)) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) (PreH4 : (p = b_v)) (PreH5 : (p ≠ (0 : Int))) (PreH6 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH7 : (INT_MIN <= p_key)) (PreH8 : (p_key <= INT_MAX)) (PreH9 : (tr0 = (make_tree (l0) (p_key) (p_value) (r0)))) ,
  ((b_2) # Ptr |-> (b_v))
  ** (store_ptb b_2 b pt0)
  ** ((&(((p) # struct "tree") ->ₛ "key")) # Int |-> (p_key))
  ** ((&(((p) # struct "tree") ->ₛ "value")) # Int |-> (p_value))
  ** ((&(((p) # struct "tree") ->ₛ "left")) # Ptr |-> (p_left))
  ** (store_tree p_left l0)
  ** ((&(((p) # struct "tree") ->ₛ "right")) # Ptr |-> (p_right))
  ** (store_tree p_right r0)
|--
  EX pt0_2 : partial_tree, EX tr0_2 : tree, EX b_v_2 : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (tr0_2)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb &(((p) # struct "tree") ->ₛ "left") b pt0_2)
  ** ((&(((p) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 tr0_2)
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (l0 : tree) (r0 : tree) (p : Int) (b_2 : Int) (b_v : Int) (p_key : Int) (p_value : Int) (p_right : Int) ,
forall (PreH1 : (p_value <= INT_MAX)) (PreH2 : (p_value >= INT_MIN)) (PreH3 : (p_key >= INT_MIN)) (PreH4 : (x < p_key)) (PreH5 : (INT_MIN <= x)) (PreH6 : (x <= INT_MAX)) (PreH7 : (p = b_v)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH10 : (INT_MIN <= p_key)) (PreH11 : (p_key <= INT_MAX)) (PreH12 : (tr0 = (make_tree (l0) (p_key) (p_value) (r0)))) ,
  ((b_2) # Ptr |-> (b_v))
  ** (store_ptb b_2 b pt0)
  ** ((&(((p) # struct "tree") ->ₛ "key")) # Int |-> (p_key))
  ** ((&(((p) # struct "tree") ->ₛ "value")) # Int |-> (p_value))
  ** ((&(((p) # struct "tree") ->ₛ "right")) # Ptr |-> (p_right))
  ** (store_tree p_right r0)
|--
  EX pt0_2 : partial_tree,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (l0)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb &(((p) # struct "tree") ->ₛ "left") b pt0_2)
)

noncomputable def insert_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (l0 : tree) (r0 : tree) (p : Int) (b_2 : Int) (b_v : Int) (p_key : Int) (p_value : Int) (p_left : Int) (p_right : Int) ,
forall (PreH1 : (p_key < x)) (PreH2 : (x >= p_key)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : (p = b_v)) (PreH6 : (p ≠ (0 : Int))) (PreH7 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH8 : (INT_MIN <= p_key)) (PreH9 : (p_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (p_key) (p_value) (r0)))) ,
  ((b_2) # Ptr |-> (b_v))
  ** (store_ptb b_2 b pt0)
  ** ((&(((p) # struct "tree") ->ₛ "key")) # Int |-> (p_key))
  ** ((&(((p) # struct "tree") ->ₛ "value")) # Int |-> (p_value))
  ** ((&(((p) # struct "tree") ->ₛ "left")) # Ptr |-> (p_left))
  ** (store_tree p_left l0)
  ** ((&(((p) # struct "tree") ->ₛ "right")) # Ptr |-> (p_right))
  ** (store_tree p_right r0)
|--
  EX pt0_2 : partial_tree, EX tr0_2 : tree, EX b_v_2 : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (tr0_2)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb &(((p) # struct "tree") ->ₛ "right") b pt0_2)
  ** ((&(((p) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 tr0_2)
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (l0 : tree) (r0 : tree) (p : Int) (b_2 : Int) (b_v : Int) (p_key : Int) (p_value : Int) (p_left : Int) ,
forall (PreH1 : (p_value <= INT_MAX)) (PreH2 : (p_value >= INT_MIN)) (PreH3 : (p_key >= INT_MIN)) (PreH4 : (p_key < x)) (PreH5 : (x >= p_key)) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)) (PreH8 : (p = b_v)) (PreH9 : (p ≠ (0 : Int))) (PreH10 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH11 : (INT_MIN <= p_key)) (PreH12 : (p_key <= INT_MAX)) (PreH13 : (tr0 = (make_tree (l0) (p_key) (p_value) (r0)))) ,
  ((b_2) # Ptr |-> (b_v))
  ** (store_ptb b_2 b pt0)
  ** ((&(((p) # struct "tree") ->ₛ "key")) # Int |-> (p_key))
  ** ((&(((p) # struct "tree") ->ₛ "value")) # Int |-> (p_value))
  ** ((&(((p) # struct "tree") ->ₛ "left")) # Ptr |-> (p_left))
  ** (store_tree p_left l0)
|--
  EX pt0_2 : partial_tree,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ ((combine_tree (pt0_2) ((tree_insert (x) (value) (r0)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb &(((p) # struct "tree") ->ₛ "right") b pt0_2)
)

noncomputable def insert_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (l0 : tree) (r0 : tree) (p : Int) (b_2 : Int) (b_v : Int) (p_key : Int) (p_value : Int) (p_left : Int) (p_right : Int) ,
forall (PreH1 : (p_key >= x)) (PreH2 : (x >= p_key)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : (p = b_v)) (PreH6 : (p ≠ (0 : Int))) (PreH7 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH8 : (INT_MIN <= p_key)) (PreH9 : (p_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (p_key) (p_value) (r0)))) ,
  ((b_2) # Ptr |-> (b_v))
  ** (store_ptb b_2 b pt0)
  ** ((&(((p) # struct "tree") ->ₛ "key")) # Int |-> (p_key))
  ** ((&(((p) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((p) # struct "tree") ->ₛ "left")) # Ptr |-> (p_left))
  ** (store_tree p_left l0)
  ** ((&(((p) # struct "tree") ->ₛ "right")) # Ptr |-> (p_right))
  ** (store_tree p_right r0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (tree_insert (x) (value) (tr)))
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (l0 : tree) (r0 : tree) (p : Int) (b_2 : Int) (b_v : Int) (p_key : Int) (p_value : Int) (p_left : Int) (p_right : Int) ,
forall (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (p_key >= INT_MIN)) (PreH4 : (p_key >= x)) (PreH5 : (x >= p_key)) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)) (PreH8 : (p = b_v)) (PreH9 : (p ≠ (0 : Int))) (PreH10 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) (PreH11 : (INT_MIN <= p_key)) (PreH12 : (p_key <= INT_MAX)) (PreH13 : (tr0 = (make_tree (l0) (p_key) (p_value) (r0)))) ,
  ((b_2) # Ptr |-> (b_v))
  ** (store_ptb b_2 b pt0)
  ** ((&(((p) # struct "tree") ->ₛ "key")) # Int |-> (p_key))
  ** ((&(((p) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((p) # struct "tree") ->ₛ "left")) # Ptr |-> (p_left))
  ** (store_tree p_left l0)
  ** ((&(((p) # struct "tree") ->ₛ "right")) # Ptr |-> (p_right))
  ** (store_tree p_right r0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (tree_insert (x) (value) (tr)))
)

noncomputable def insert_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (b_v = (0 : Int))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  ((&(((retval) # struct "tree") ->ₛ "key")) # Int |-> (x))
  ** ((&(((retval) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((retval) # struct "tree") ->ₛ "left")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "tree") ->ₛ "right")) # Ptr |-> ((0 : Int)))
  ** (store_ptb b_2 b pt0)
  ** ((b_2) # Ptr |-> (retval))
  ** (store_tree b_v tr0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (tree_insert (x) (value) (tr)))
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v : Int) (retval : Int) ,
forall (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (b_v = (0 : Int))) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)) (PreH8 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  ((&(((retval) # struct "tree") ->ₛ "key")) # Int |-> (x))
  ** ((&(((retval) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((retval) # struct "tree") ->ₛ "left")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "tree") ->ₛ "right")) # Ptr |-> ((0 : Int)))
  ** (store_ptb b_2 b pt0)
  ** ((b_2) # Ptr |-> (retval))
  ** (store_tree b_v tr0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (tree_insert (x) (value) (tr)))
)

noncomputable def insert_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v : Int) ,
forall (PreH1 : (b_v = (0 : Int))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) (PreH4 : ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr)))) ,
  (store_ptb b_2 b pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v tr0)
|--
  “ (b_v = (0 : Int)) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ ((combine_tree (pt0) ((tree_insert (x) (value) (tr0)))) = (tree_insert (x) (value) (tr))) ”
  &&  (store_ptb b_2 b pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v tr0)

noncomputable def insert_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : mapping) (b : Int) (x : Int) (value : Int) ,
  (EX b_v : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr |-> (b_v))
  ** (Bst.store_map b_v m))
|--
  EX tr : tree,
  (EX b_v_3 : Int,
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr |-> (b_v_3))
  ** (store_tree b_v_3 tr))
  **
  (  (EX b_v_4 : Int,
  ((b) # Ptr |-> (b_v_4))
  ** (store_tree b_v_4 (tree_insert (x) (value) (tr))))
  -*
  (EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (Bst.store_map b_v_2 (map_insert (x) (value) (m)))))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_insert_safety_wit_1 : insert_safety_wit_1 (programVariables := programVariables)
  proof_of_insert_safety_wit_2 : insert_safety_wit_2 (programVariables := programVariables)
  proof_of_insert_safety_wit_3 : insert_safety_wit_3 (programVariables := programVariables)
  proof_of_insert_safety_wit_4 : insert_safety_wit_4 (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_1 : insert_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_insert_entail_wit_1 : insert_entail_wit_1 (programVariables := programVariables)
  proof_of_insert_entail_wit_2 : insert_entail_wit_2 (programVariables := programVariables)
  proof_of_insert_entail_wit_3_1 : insert_entail_wit_3_1 (programVariables := programVariables)
  proof_of_insert_entail_wit_3_2 : insert_entail_wit_3_2 (programVariables := programVariables)
  proof_of_insert_return_wit_1 : insert_return_wit_1 (programVariables := programVariables)
  proof_of_insert_return_wit_2 : insert_return_wit_2 (programVariables := programVariables)
  proof_of_insert_low_level_spec_entail_high_level_spec : insert_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.bst_insert_goal
