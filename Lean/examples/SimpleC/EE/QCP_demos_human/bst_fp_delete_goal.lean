import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program
import SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program_spec
import SimpleC.EE.QCP_demos_human.bst_fp_def_h_program
import SimpleC.EE.QCP_demos_LLM.bst_fp_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.bst_fp_delete_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program
open SimpleC.EE.QCP_demos_human.bst_fp_def_h_program
open SimpleC.EE.QCP_demos_LLM
open SimpleC.EE.QCP_demos_LLM.Bst
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance bst_fp_delete_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def replace_min_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (k : Int) (v : Int) (b : Int) (ptr : Int) (b_v : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v_2 : Int) (fa : Int) ,
forall (PreH1 : (tr = (combine_tree (pt0) (tr0)))) (PreH2 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH3 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH4 : (b_v_2 ≠ (0 : Int))) (PreH5 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH6 : (ptr ≠ (0 : Int))) (PreH7 : (INT_MIN <= k)) (PreH8 : (k <= INT_MAX)) (PreH9 : (b_v ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Ptr |-> (b_2))
  ** ((b_2) # Ptr |-> (b_v_2))
  ** ((( &( "fa" ) )) # Ptr |-> (fa))
  ** (store_ptb b_2 b fa ptr pt0)
  ** (store_tree b_v_2 fa tr0)
  ** ((( &( "ptr" ) )) # Ptr |-> (ptr))
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def replace_min_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (k : Int) (v : Int) (b : Int) (ptr : Int) (b_v : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v_2 : Int) (fa : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (INT_MIN <= b_v_key)) (PreH2 : (b_v_key <= INT_MAX)) (PreH3 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH4 : (tr = (combine_tree (pt0) (tr0)))) (PreH5 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH6 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH7 : (b_v_2 ≠ (0 : Int))) (PreH8 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH9 : (ptr ≠ (0 : Int))) (PreH10 : (INT_MIN <= k)) (PreH11 : (k <= INT_MAX)) (PreH12 : (b_v ≠ (0 : Int))) ,
  ((( &( "b" ) )) # Ptr |-> (b_2))
  ** ((b_2) # Ptr |-> (b_v_2))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((( &( "fa" ) )) # Ptr |-> (fa))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v_2 l0)
  ** ((&(((b_v_2) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v_2 r0)
  ** (store_ptb b_2 b fa ptr pt0)
  ** ((( &( "ptr" ) )) # Ptr |-> (ptr))
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def replace_min_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (k : Int) (v : Int) (b : Int) (ptr : Int) (b_v : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v_2 : Int) (fa : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_left = (0 : Int))) (PreH2 : (INT_MIN <= b_v_key)) (PreH3 : (b_v_key <= INT_MAX)) (PreH4 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH5 : (tr = (combine_tree (pt0) (tr0)))) (PreH6 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH7 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH8 : (b_v_2 ≠ (0 : Int))) (PreH9 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH10 : (ptr ≠ (0 : Int))) (PreH11 : (INT_MIN <= k)) (PreH12 : (k <= INT_MAX)) (PreH13 : (b_v ≠ (0 : Int))) ,
  ((( &( "to_free" ) )) # Ptr |-> (b_v_2))
  ** ((( &( "b" ) )) # Ptr |-> (b_2))
  ** ((b_2) # Ptr |-> (b_v_2))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((( &( "fa" ) )) # Ptr |-> (fa))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v_2 l0)
  ** ((&(((b_v_2) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v_2 r0)
  ** (store_ptb b_2 b fa ptr pt0)
  ** ((( &( "ptr" ) )) # Ptr |-> (ptr))
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def replace_min_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (k : Int) (v : Int) (b : Int) (ptr : Int) (b_v : Int) ,
forall (PreH1 : (ptr ≠ (0 : Int))) (PreH2 : (INT_MIN <= k)) (PreH3 : (k <= INT_MAX)) (PreH4 : (b_v ≠ (0 : Int))) ,
  ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (v))
  ** ((b) # Ptr |-> (b_v))
  ** (store_tree b_v ptr tr)
|--
  EX pt0 : partial_tree, EX tr0 : tree, EX b_v_2 : Int,
  “ (tr = (combine_tree (pt0) (tr0))) ” &&
  “ ((min_key (k) (tr)) = (min_key (k) (tr0))) ” &&
  “ ((min_value (v) (tr)) = (min_value (v) (tr0))) ” &&
  “ (b_v_2 ≠ (0 : Int)) ” &&
  “ ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0))))) ” &&
  “ (ptr ≠ (0 : Int)) ” &&
  “ (INT_MIN <= k) ” &&
  “ (k <= INT_MAX) ” &&
  “ (b_v ≠ (0 : Int)) ”
  &&  ((b) # Ptr |-> (b_v_2))
  ** (store_ptb b b ptr ptr pt0)
  ** (store_tree b_v_2 ptr tr0)
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (v))
) ∨
(
forall (tr : tree) (k : Int) (ptr : Int) (b_v : Int) ,
forall (PreH1 : (ptr ≠ (0 : Int))) (PreH2 : (INT_MIN <= k)) (PreH3 : (k <= INT_MAX)) (PreH4 : (b_v ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((delete_min (tr)) = (combine_tree (empty_partial_tree) ((delete_min (tr))))) ” &&
  “ (tr = (combine_tree (empty_partial_tree) (tr))) ”
  &&  emp
)

noncomputable def replace_min_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (k : Int) (ptr : Int) (b_v : Int) ,
forall (PreH1 : (ptr ≠ (0 : Int))) (PreH2 : (INT_MIN <= k)) (PreH3 : (k <= INT_MAX)) (PreH4 : (b_v ≠ (0 : Int))) ,
  ((delete_min (tr)) = (combine_tree (empty_partial_tree) ((delete_min (tr)))))

noncomputable def replace_min_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (k : Int) (ptr : Int) (b_v : Int) ,
forall (PreH1 : (ptr ≠ (0 : Int))) (PreH2 : (INT_MIN <= k)) (PreH3 : (k <= INT_MAX)) (PreH4 : (b_v ≠ (0 : Int))) ,
  (tr = (combine_tree (empty_partial_tree) (tr)))

noncomputable def replace_min_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (k : Int) (v : Int) (b : Int) (ptr : Int) (b_v : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v_2 : Int) (fa : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_left ≠ (0 : Int))) (PreH2 : (INT_MIN <= b_v_key)) (PreH3 : (b_v_key <= INT_MAX)) (PreH4 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH5 : (tr = (combine_tree (pt0) (tr0)))) (PreH6 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH7 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH8 : (b_v_2 ≠ (0 : Int))) (PreH9 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH10 : (ptr ≠ (0 : Int))) (PreH11 : (INT_MIN <= k)) (PreH12 : (k <= INT_MAX)) (PreH13 : (b_v ≠ (0 : Int))) ,
  ((b_2) # Ptr |-> (b_v_2))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v_2 l0)
  ** ((&(((b_v_2) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v_2 r0)
  ** (store_ptb b_2 b fa ptr pt0)
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (v))
|--
  EX pt0_2 : partial_tree, EX tr0_2 : tree, EX b_v_3 : Int,
  “ (tr = (combine_tree (pt0_2) (tr0_2))) ” &&
  “ ((min_key (k) (tr)) = (min_key (k) (tr0_2))) ” &&
  “ ((min_value (v) (tr)) = (min_value (v) (tr0_2))) ” &&
  “ (b_v_3 ≠ (0 : Int)) ” &&
  “ ((delete_min (tr)) = (combine_tree (pt0_2) ((delete_min (tr0_2))))) ” &&
  “ (ptr ≠ (0 : Int)) ” &&
  “ (INT_MIN <= k) ” &&
  “ (k <= INT_MAX) ” &&
  “ (b_v ≠ (0 : Int)) ”
  &&  ((&(((b_v_2) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_3))
  ** (store_ptb &(((b_v_2) # struct "tree") ->ₛ "left") b b_v_2 ptr pt0_2)
  ** (store_tree b_v_3 b_v_2 tr0_2)
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (v))
) ∨
(
forall (tr : tree) (k : Int) (v : Int) (b : Int) (ptr : Int) (b_v : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v_2 : Int) (fa : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_value <= INT_MAX)) (PreH2 : (b_v_value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (b_v_left ≠ (0 : Int))) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (tr = (combine_tree (pt0) (tr0)))) (PreH9 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH10 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH11 : (b_v_2 ≠ (0 : Int))) (PreH12 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH13 : (ptr ≠ (0 : Int))) (PreH14 : (INT_MIN <= k)) (PreH15 : (k <= INT_MAX)) (PreH16 : (b_v ≠ (0 : Int))) ,
  ((b_2) # Ptr |-> (b_v_2))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v_2 r0)
  ** (store_ptb b_2 b fa ptr pt0)
|--
  EX pt0_2 : partial_tree,
  “ (tr = (combine_tree (pt0_2) (l0))) ” &&
  “ ((min_key (k) (tr)) = (min_key (k) (l0))) ” &&
  “ ((min_value (v) (tr)) = (min_value (v) (l0))) ” &&
  “ (b_v_left ≠ (0 : Int)) ” &&
  “ ((delete_min (tr)) = (combine_tree (pt0_2) ((delete_min (l0))))) ” &&
  “ (ptr ≠ (0 : Int)) ” &&
  “ (INT_MIN <= k) ” &&
  “ (k <= INT_MAX) ” &&
  “ (b_v ≠ (0 : Int)) ”
  &&  (store_ptb &(((b_v_2) # struct "tree") ->ₛ "left") b b_v_2 ptr pt0_2)
)

noncomputable def replace_min_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (k : Int) (v : Int) (b : Int) (ptr : Int) (b_v : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v_2 : Int) (fa : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) (l0_2 : tree) (r0_2 : tree) (b_v_right_key : Int) (b_v_right_value : Int) (b_v_right_left : Int) (b_v_right_right : Int) ,
forall (PreH1 : (INT_MIN <= b_v_right_key)) (PreH2 : (b_v_right_key <= INT_MAX)) (PreH3 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH4 : (b_v_right ≠ (0 : Int))) (PreH5 : (b_v_left = (0 : Int))) (PreH6 : (INT_MIN <= b_v_key)) (PreH7 : (b_v_key <= INT_MAX)) (PreH8 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH9 : (tr = (combine_tree (pt0) (tr0)))) (PreH10 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH11 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH12 : (b_v_2 ≠ (0 : Int))) (PreH13 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH14 : (ptr ≠ (0 : Int))) (PreH15 : (INT_MIN <= k)) (PreH16 : (k <= INT_MAX)) (PreH17 : (b_v ≠ (0 : Int))) ,
  ((b_2) # Ptr |-> (b_v_right))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0_2)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0_2)
  ** (store_tree b_v_left b_v_2 l0)
  ** (store_ptb b_2 b fa ptr pt0)
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
|--
  EX ptr_key : Int, EX ptr_value : Int, EX b_v_3 : Int,
  “ (ptr_key = (min_key (k) (tr))) ” &&
  “ (ptr_value = (min_value (v) (tr))) ” &&
  “ (INT_MIN <= ptr_key) ” &&
  “ (ptr_key <= INT_MAX) ”
  &&  ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (ptr_key))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (ptr_value))
  ** ((b) # Ptr |-> (b_v_3))
  ** (store_tree b_v_3 ptr (delete_min (tr)))
) ∨
(
forall (tr : tree) (k : Int) (v : Int) (b : Int) (ptr : Int) (b_v : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v_2 : Int) (fa : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) (l0_2 : tree) (r0_2 : tree) (b_v_right_key : Int) (b_v_right_value : Int) (b_v_right_left : Int) (b_v_right_right : Int) ,
forall (PreH1 : (b_v_right_value <= INT_MAX)) (PreH2 : (b_v_right_value >= INT_MIN)) (PreH3 : (b_v_right_key >= INT_MIN)) (PreH4 : (INT_MIN <= b_v_right_key)) (PreH5 : (b_v_right_key <= INT_MAX)) (PreH6 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH7 : (b_v_right ≠ (0 : Int))) (PreH8 : (b_v_left = (0 : Int))) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH12 : (tr = (combine_tree (pt0) (tr0)))) (PreH13 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH14 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH15 : (b_v_2 ≠ (0 : Int))) (PreH16 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH17 : (ptr ≠ (0 : Int))) (PreH18 : (INT_MIN <= k)) (PreH19 : (k <= INT_MAX)) (PreH20 : (b_v ≠ (0 : Int))) ,
  ((b_2) # Ptr |-> (b_v_right))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0_2)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0_2)
  ** (store_tree b_v_left b_v_2 l0)
  ** (store_ptb b_2 b fa ptr pt0)
|--
  EX b_v_3 : Int,
  “ (b_v_value = (min_value (v) (tr))) ” &&
  “ (b_v_key = (min_key (k) (tr))) ” &&
  “ (b_v_value = (min_value (v) (tr))) ” &&
  “ (b_v_key = (min_key (k) (tr))) ” &&
  “ (INT_MIN <= (min_key (k) (tr))) ” &&
  “ ((min_key (k) (tr)) <= INT_MAX) ”
  &&  ((b) # Ptr |-> (b_v_3))
  ** (store_tree b_v_3 ptr (delete_min (tr)))
)

noncomputable def replace_min_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (k : Int) (v : Int) (b : Int) (ptr : Int) (b_v : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v_2 : Int) (fa : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_right = (0 : Int))) (PreH2 : (b_v_left = (0 : Int))) (PreH3 : (INT_MIN <= b_v_key)) (PreH4 : (b_v_key <= INT_MAX)) (PreH5 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH6 : (tr = (combine_tree (pt0) (tr0)))) (PreH7 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH8 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH9 : (b_v_2 ≠ (0 : Int))) (PreH10 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH11 : (ptr ≠ (0 : Int))) (PreH12 : (INT_MIN <= k)) (PreH13 : (k <= INT_MAX)) (PreH14 : (b_v ≠ (0 : Int))) ,
  ((b_2) # Ptr |-> (b_v_right))
  ** (store_tree b_v_left b_v_2 l0)
  ** (store_tree b_v_right b_v_2 r0)
  ** (store_ptb b_2 b fa ptr pt0)
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
|--
  EX ptr_key : Int, EX ptr_value : Int, EX b_v_3 : Int,
  “ (ptr_key = (min_key (k) (tr))) ” &&
  “ (ptr_value = (min_value (v) (tr))) ” &&
  “ (INT_MIN <= ptr_key) ” &&
  “ (ptr_key <= INT_MAX) ”
  &&  ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (ptr_key))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (ptr_value))
  ** ((b) # Ptr |-> (b_v_3))
  ** (store_tree b_v_3 ptr (delete_min (tr)))
) ∨
(
forall (tr : tree) (k : Int) (v : Int) (b : Int) (ptr : Int) (b_v : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v_2 : Int) (fa : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_right = (0 : Int))) (PreH2 : (b_v_left = (0 : Int))) (PreH3 : (INT_MIN <= b_v_key)) (PreH4 : (b_v_key <= INT_MAX)) (PreH5 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH6 : (tr = (combine_tree (pt0) (tr0)))) (PreH7 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH8 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH9 : (b_v_2 ≠ (0 : Int))) (PreH10 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH11 : (ptr ≠ (0 : Int))) (PreH12 : (INT_MIN <= k)) (PreH13 : (k <= INT_MAX)) (PreH14 : (b_v ≠ (0 : Int))) ,
  ((b_2) # Ptr |-> (b_v_right))
  ** (store_tree b_v_left b_v_2 l0)
  ** (store_tree b_v_right b_v_2 r0)
  ** (store_ptb b_2 b fa ptr pt0)
|--
  EX b_v_3 : Int,
  “ (b_v_value = (min_value (v) (tr))) ” &&
  “ (b_v_key = (min_key (k) (tr))) ” &&
  “ (b_v_value = (min_value (v) (tr))) ” &&
  “ (b_v_key = (min_key (k) (tr))) ” &&
  “ (INT_MIN <= (min_key (k) (tr))) ” &&
  “ ((min_key (k) (tr)) <= INT_MAX) ”
  &&  ((b) # Ptr |-> (b_v_3))
  ** (store_tree b_v_3 ptr (delete_min (tr)))
)

noncomputable def replace_min_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (k : Int) (v : Int) (b : Int) (ptr : Int) (b_v : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v_2 : Int) (fa : Int) ,
forall (PreH1 : (tr = (combine_tree (pt0) (tr0)))) (PreH2 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH3 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH4 : (b_v_2 ≠ (0 : Int))) (PreH5 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH6 : (ptr ≠ (0 : Int))) (PreH7 : (INT_MIN <= k)) (PreH8 : (k <= INT_MAX)) (PreH9 : (b_v ≠ (0 : Int))) ,
  ((b_2) # Ptr |-> (b_v_2))
  ** (store_ptb b_2 b fa ptr pt0)
  ** (store_tree b_v_2 fa tr0)
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (v))
|--
  “ (b_v_2 ≠ (0 : Int)) ” &&
  “ (tr = (combine_tree (pt0) (tr0))) ” &&
  “ ((min_key (k) (tr)) = (min_key (k) (tr0))) ” &&
  “ ((min_value (v) (tr)) = (min_value (v) (tr0))) ” &&
  “ (b_v_2 ≠ (0 : Int)) ” &&
  “ ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0))))) ” &&
  “ (ptr ≠ (0 : Int)) ” &&
  “ (INT_MIN <= k) ” &&
  “ (k <= INT_MAX) ” &&
  “ (b_v ≠ (0 : Int)) ”
  &&  ((b_2) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 fa tr0)
  ** (store_ptb b_2 b fa ptr pt0)
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (v))

noncomputable def replace_min_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (k : Int) (v : Int) (b : Int) (ptr : Int) (b_v : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v_2 : Int) (fa : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_right ≠ (0 : Int))) (PreH2 : (b_v_left = (0 : Int))) (PreH3 : (INT_MIN <= b_v_key)) (PreH4 : (b_v_key <= INT_MAX)) (PreH5 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH6 : (tr = (combine_tree (pt0) (tr0)))) (PreH7 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH8 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH9 : (b_v_2 ≠ (0 : Int))) (PreH10 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH11 : (ptr ≠ (0 : Int))) (PreH12 : (INT_MIN <= k)) (PreH13 : (k <= INT_MAX)) (PreH14 : (b_v ≠ (0 : Int))) ,
  ((b_2) # Ptr |-> (b_v_2))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v_2 l0)
  ** ((&(((b_v_2) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v_2 r0)
  ** (store_ptb b_2 b fa ptr pt0)
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (v))
|--
  “ (b_v_right ≠ (0 : Int)) ” &&
  “ (b_v_right ≠ (0 : Int)) ” &&
  “ (b_v_left = (0 : Int)) ” &&
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ” &&
  “ (tr = (combine_tree (pt0) (tr0))) ” &&
  “ ((min_key (k) (tr)) = (min_key (k) (tr0))) ” &&
  “ ((min_value (v) (tr)) = (min_value (v) (tr0))) ” &&
  “ (b_v_2 ≠ (0 : Int)) ” &&
  “ ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0))))) ” &&
  “ (ptr ≠ (0 : Int)) ” &&
  “ (INT_MIN <= k) ” &&
  “ (k <= INT_MAX) ” &&
  “ (b_v ≠ (0 : Int)) ”
  &&  ((b_2) # Ptr |-> (b_v_2))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v_2 r0)
  ** ((&(((b_v_2) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v_2 l0)
  ** (store_ptb b_2 b fa ptr pt0)
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (k))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (v))

noncomputable def replace_min_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (k : Int) (v : Int) (b : Int) (ptr : Int) (b_v : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v_2 : Int) (fa : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) (l0_2 : tree) (r0_2 : tree) (b_v_right_key : Int) (b_v_right_value : Int) (b_v_right_left : Int) (b_v_right_right : Int) ,
forall (PreH1 : (INT_MIN <= b_v_right_key)) (PreH2 : (b_v_right_key <= INT_MAX)) (PreH3 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH4 : (b_v_right ≠ (0 : Int))) (PreH5 : (b_v_left = (0 : Int))) (PreH6 : (INT_MIN <= b_v_key)) (PreH7 : (b_v_key <= INT_MAX)) (PreH8 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH9 : (tr = (combine_tree (pt0) (tr0)))) (PreH10 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH11 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH12 : (b_v_2 ≠ (0 : Int))) (PreH13 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH14 : (ptr ≠ (0 : Int))) (PreH15 : (INT_MIN <= k)) (PreH16 : (k <= INT_MAX)) (PreH17 : (b_v ≠ (0 : Int))) ,
  ((b_2) # Ptr |-> (b_v_right))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0_2)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0_2)
  ** ((&(((b_v_2) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v_2 l0)
  ** (store_ptb b_2 b fa ptr pt0)
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
|--
  “ (INT_MIN <= b_v_right_key) ” &&
  “ (b_v_right_key <= INT_MAX) ” &&
  “ (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2))) ” &&
  “ (b_v_right ≠ (0 : Int)) ” &&
  “ (b_v_left = (0 : Int)) ” &&
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ” &&
  “ (tr = (combine_tree (pt0) (tr0))) ” &&
  “ ((min_key (k) (tr)) = (min_key (k) (tr0))) ” &&
  “ ((min_value (v) (tr)) = (min_value (v) (tr0))) ” &&
  “ (b_v_2 ≠ (0 : Int)) ” &&
  “ ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0))))) ” &&
  “ (ptr ≠ (0 : Int)) ” &&
  “ (INT_MIN <= k) ” &&
  “ (k <= INT_MAX) ” &&
  “ (b_v ≠ (0 : Int)) ”
  &&  ((&(((b_v_2) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** ((b_2) # Ptr |-> (b_v_right))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0_2)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0_2)
  ** (store_tree b_v_left b_v_2 l0)
  ** (store_ptb b_2 b fa ptr pt0)
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))

noncomputable def replace_min_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (k : Int) (v : Int) (b : Int) (ptr : Int) (b_v : Int) (pt0 : partial_tree) (tr0 : tree) (b_2 : Int) (b_v_2 : Int) (fa : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_right = (0 : Int))) (PreH2 : (b_v_left = (0 : Int))) (PreH3 : (INT_MIN <= b_v_key)) (PreH4 : (b_v_key <= INT_MAX)) (PreH5 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH6 : (tr = (combine_tree (pt0) (tr0)))) (PreH7 : ((min_key (k) (tr)) = (min_key (k) (tr0)))) (PreH8 : ((min_value (v) (tr)) = (min_value (v) (tr0)))) (PreH9 : (b_v_2 ≠ (0 : Int))) (PreH10 : ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0)))))) (PreH11 : (ptr ≠ (0 : Int))) (PreH12 : (INT_MIN <= k)) (PreH13 : (k <= INT_MAX)) (PreH14 : (b_v ≠ (0 : Int))) ,
  ((b_2) # Ptr |-> (b_v_right))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v_2 l0)
  ** ((&(((b_v_2) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v_2 r0)
  ** (store_ptb b_2 b fa ptr pt0)
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
|--
  “ (b_v_right = (0 : Int)) ” &&
  “ (b_v_left = (0 : Int)) ” &&
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ” &&
  “ (tr = (combine_tree (pt0) (tr0))) ” &&
  “ ((min_key (k) (tr)) = (min_key (k) (tr0))) ” &&
  “ ((min_value (v) (tr)) = (min_value (v) (tr0))) ” &&
  “ (b_v_2 ≠ (0 : Int)) ” &&
  “ ((delete_min (tr)) = (combine_tree (pt0) ((delete_min (tr0))))) ” &&
  “ (ptr ≠ (0 : Int)) ” &&
  “ (INT_MIN <= k) ” &&
  “ (k <= INT_MAX) ” &&
  “ (b_v ≠ (0 : Int)) ”
  &&  ((&(((b_v_2) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** ((&(((b_v_2) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** ((b_2) # Ptr |-> (b_v_right))
  ** (store_tree b_v_left b_v_2 l0)
  ** (store_tree b_v_right b_v_2 r0)
  ** (store_ptb b_2 b fa ptr pt0)
  ** ((&(((ptr) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((ptr) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))

noncomputable def replace_min_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (tr0 : tree) (b : Int) (b_v : Int) (fa : Int) ,
forall (PreH1 : (b_v ≠ (0 : Int))) ,
  ((b) # Ptr |-> (b_v))
  ** (store_tree b_v fa tr0)
|--
  EX l0 : tree, EX r0 : tree, EX b_v_key : Int, EX b_v_value : Int, EX b_v_left : Int, EX b_v_right : Int,
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  ((b) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
) ∨
(
forall (tr : tree) (tr0 : tree) (b_v : Int) (fa : Int) ,
forall (PreH1 : (b_v ≠ (0 : Int))) ,
  (store_tree b_v fa tr0)
|--
  EX l0 : tree, EX r0 : tree, EX b_v_key : Int, EX b_v_value : Int, EX b_v_left : Int, EX b_v_right : Int,
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
)

noncomputable def replace_min_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (tr0 : tree) (b : Int) (b_v : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_right ≠ (0 : Int))) ,
  ((b) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v tr0)
|--
  EX l0 : tree, EX r0 : tree, EX b_v_right_key : Int, EX b_v_right_value : Int, EX b_v_right_left : Int, EX b_v_right_right : Int,
  “ (INT_MIN <= b_v_right_key) ” &&
  “ (b_v_right_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0))) ”
  &&  ((b) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (b_v))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0)
) ∨
(
forall (tr : tree) (tr0 : tree) (b_v : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_right ≠ (0 : Int))) ,
  (store_tree b_v_right b_v tr0)
|--
  EX l0 : tree, EX r0 : tree, EX b_v_right_key : Int, EX b_v_right_value : Int, EX b_v_right_left : Int, EX b_v_right_right : Int,
  “ (INT_MIN <= b_v_right_key) ” &&
  “ (b_v_right_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0))) ”
  &&  ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (b_v))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0)
)

noncomputable def Delete_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (b_v : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) ,
  ((( &( "fa" ) )) # Ptr |->_)
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((b) # Ptr |-> (b_v))
  ** (store_tree b_v (0 : Int) tr)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Delete_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) ,
forall (PreH1 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) ,
  ((( &( "fa" ) )) # Ptr |-> (fa))
  ** ((( &( "b" ) )) # Ptr |-> (b_2))
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v fa tr0)
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def Delete_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) ,
forall (PreH1 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) ,
  ((( &( "fa" ) )) # Ptr |-> (fa))
  ** ((( &( "b" ) )) # Ptr |-> (b_2))
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v fa tr0)
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Delete_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_key >= x)) (PreH2 : (x >= b_v_key)) (PreH3 : (INT_MIN <= b_v_key)) (PreH4 : (b_v_key <= INT_MAX)) (PreH5 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH6 : (b_v ≠ (0 : Int))) (PreH7 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH8 : (INT_MIN <= x)) (PreH9 : (x <= INT_MAX)) ,
  ((( &( "b" ) )) # Ptr |-> (b_2))
  ** ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((( &( "fa" ) )) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Delete_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_right = (0 : Int))) (PreH2 : (b_v_key >= x)) (PreH3 : (x >= b_v_key)) (PreH4 : (INT_MIN <= b_v_key)) (PreH5 : (b_v_key <= INT_MAX)) (PreH6 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH7 : (b_v ≠ (0 : Int))) (PreH8 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH9 : (INT_MIN <= x)) (PreH10 : (x <= INT_MAX)) ,
  ((( &( "to_free" ) )) # Ptr |-> (b_v))
  ** ((( &( "b" ) )) # Ptr |-> (b_2))
  ** ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((( &( "fa" ) )) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Delete_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_right ≠ (0 : Int))) (PreH2 : (b_v_key >= x)) (PreH3 : (x >= b_v_key)) (PreH4 : (INT_MIN <= b_v_key)) (PreH5 : (b_v_key <= INT_MAX)) (PreH6 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH7 : (b_v ≠ (0 : Int))) (PreH8 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH9 : (INT_MIN <= x)) (PreH10 : (x <= INT_MAX)) ,
  ((( &( "b" ) )) # Ptr |-> (b_2))
  ** ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((( &( "fa" ) )) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Delete_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_left = (0 : Int))) (PreH2 : (b_v_right ≠ (0 : Int))) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (b_v ≠ (0 : Int))) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)) ,
  ((( &( "to_free" ) )) # Ptr |-> (b_v))
  ** ((( &( "b" ) )) # Ptr |-> (b_2))
  ** ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((( &( "fa" ) )) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Delete_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_right = (0 : Int))) (PreH2 : (b_v_left = (0 : Int))) (PreH3 : (b_v_right ≠ (0 : Int))) (PreH4 : (b_v_key >= x)) (PreH5 : (x >= b_v_key)) (PreH6 : (INT_MIN <= b_v_key)) (PreH7 : (b_v_key <= INT_MAX)) (PreH8 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH9 : (b_v ≠ (0 : Int))) (PreH10 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH11 : (INT_MIN <= x)) (PreH12 : (x <= INT_MAX)) ,
  ((( &( "to_free" ) )) # Ptr |-> (b_v))
  ** ((( &( "b" ) )) # Ptr |-> (b_2))
  ** ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((( &( "fa" ) )) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ False ”

noncomputable def Delete_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (b_v : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) ,
  ((b) # Ptr |-> (b_v))
  ** (store_tree b_v (0 : Int) tr)
|--
  EX pt0 : partial_tree, EX tr0 : tree, EX b_v_2 : Int,
  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  (store_ptb b b (0 : Int) (0 : Int) pt0)
  ** ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (0 : Int) tr0)
) ∨
(
forall (tr : tree) (x : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) ,
  TT && emp 
|--
  “ ((combine_tree (empty_partial_tree) ((tree_delete (x) (tr)))) = (tree_delete (x) (tr))) ”
  &&  emp
)

noncomputable def Delete_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (x : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) ,
  ((combine_tree (empty_partial_tree) ((tree_delete (x) (tr)))) = (tree_delete (x) (tr)))

noncomputable def Delete_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (x < b_v_key)) (PreH2 : (INT_MIN <= b_v_key)) (PreH3 : (b_v_key <= INT_MAX)) (PreH4 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH5 : (b_v ≠ (0 : Int))) (PreH6 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH7 : (INT_MIN <= x)) (PreH8 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  EX pt0_2 : partial_tree, EX tr0_2 : tree, EX b_v_2 : Int,
  “ ((combine_tree (pt0_2) ((tree_delete (x) (tr0_2)))) = (tree_delete (x) (tr))) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  (store_ptb &(((b_v) # struct "tree") ->ₛ "left") b b_v (0 : Int) pt0_2)
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 b_v tr0_2)
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_value <= INT_MAX)) (PreH2 : (b_v_value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (x < b_v_key)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (b_v ≠ (0 : Int))) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  EX pt0_2 : partial_tree,
  “ ((combine_tree (pt0_2) ((tree_delete (x) (l0)))) = (tree_delete (x) (tr))) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  (store_ptb &(((b_v) # struct "tree") ->ₛ "left") b b_v (0 : Int) pt0_2)
)

noncomputable def Delete_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_key < x)) (PreH2 : (x >= b_v_key)) (PreH3 : (INT_MIN <= b_v_key)) (PreH4 : (b_v_key <= INT_MAX)) (PreH5 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH6 : (b_v ≠ (0 : Int))) (PreH7 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH8 : (INT_MIN <= x)) (PreH9 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  EX pt0_2 : partial_tree, EX tr0_2 : tree, EX b_v_2 : Int,
  “ ((combine_tree (pt0_2) ((tree_delete (x) (tr0_2)))) = (tree_delete (x) (tr))) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  (store_ptb &(((b_v) # struct "tree") ->ₛ "right") b b_v (0 : Int) pt0_2)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 b_v tr0_2)
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) ,
forall (PreH1 : (b_v_value <= INT_MAX)) (PreH2 : (b_v_value >= INT_MIN)) (PreH3 : (b_v_key >= INT_MIN)) (PreH4 : (b_v_key < x)) (PreH5 : (x >= b_v_key)) (PreH6 : (INT_MIN <= b_v_key)) (PreH7 : (b_v_key <= INT_MAX)) (PreH8 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH9 : (b_v ≠ (0 : Int))) (PreH10 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH11 : (INT_MIN <= x)) (PreH12 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  EX pt0_2 : partial_tree,
  “ ((combine_tree (pt0_2) ((tree_delete (x) (r0)))) = (tree_delete (x) (tr))) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  (store_ptb &(((b_v) # struct "tree") ->ₛ "right") b b_v (0 : Int) pt0_2)
)

noncomputable def Delete_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) ,
forall (PreH1 : (b_v = (0 : Int))) (PreH2 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) ,
  (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v fa tr0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (0 : Int) (tree_delete (x) (tr)))
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) ,
forall (PreH1 : (b_v = (0 : Int))) (PreH2 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) ,
  (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v fa tr0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (0 : Int) (tree_delete (x) (tr)))
)

noncomputable def Delete_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) (l0_2 : tree) (r0_2 : tree) (b_v_right_key : Int) (b_v_right_value : Int) (ptr_key : Int) (ptr_value : Int) (b_v_2 : Int) ,
forall (PreH1 : (ptr_key = (min_key (b_v_key) ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))))) (PreH2 : (ptr_value = (min_value (b_v_value) ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))))) (PreH3 : (INT_MIN <= ptr_key)) (PreH4 : (ptr_key <= INT_MAX)) (PreH5 : (INT_MIN <= b_v_right_key)) (PreH6 : (b_v_right_key <= INT_MAX)) (PreH7 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH8 : (b_v_left ≠ (0 : Int))) (PreH9 : (b_v_right ≠ (0 : Int))) (PreH10 : (b_v_key >= x)) (PreH11 : (x >= b_v_key)) (PreH12 : (INT_MIN <= b_v_key)) (PreH13 : (b_v_key <= INT_MAX)) (PreH14 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH15 : (b_v ≠ (0 : Int))) (PreH16 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH17 : (INT_MIN <= x)) (PreH18 : (x <= INT_MAX)) ,
  ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (ptr_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (ptr_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 b_v (delete_min ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))))
  ** ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  EX b_v_3 : Int,
  ((b) # Ptr |-> (b_v_3))
  ** (store_tree b_v_3 (0 : Int) (tree_delete (x) (tr)))
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) (l0_2 : tree) (r0_2 : tree) (b_v_right_key : Int) (b_v_right_value : Int) (ptr_key : Int) (ptr_value : Int) (b_v_2 : Int) ,
forall (PreH1 : (ptr_value <= INT_MAX)) (PreH2 : (ptr_value >= INT_MIN)) (PreH3 : (ptr_key >= INT_MIN)) (PreH4 : (ptr_key = (min_key (b_v_key) ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))))) (PreH5 : (ptr_value = (min_value (b_v_value) ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))))) (PreH6 : (INT_MIN <= ptr_key)) (PreH7 : (ptr_key <= INT_MAX)) (PreH8 : (INT_MIN <= b_v_right_key)) (PreH9 : (b_v_right_key <= INT_MAX)) (PreH10 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH11 : (b_v_left ≠ (0 : Int))) (PreH12 : (b_v_right ≠ (0 : Int))) (PreH13 : (b_v_key >= x)) (PreH14 : (x >= b_v_key)) (PreH15 : (INT_MIN <= b_v_key)) (PreH16 : (b_v_key <= INT_MAX)) (PreH17 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH18 : (b_v ≠ (0 : Int))) (PreH19 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH20 : (INT_MIN <= x)) (PreH21 : (x <= INT_MAX)) ,
  ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (ptr_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (ptr_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 b_v (delete_min ((make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))))
  ** ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  EX b_v_3 : Int,
  ((b) # Ptr |-> (b_v_3))
  ** (store_tree b_v_3 (0 : Int) (tree_delete (x) (tr)))
)

noncomputable def Delete_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) (l0_2 : tree) (r0_2 : tree) (b_v_right_key : Int) (b_v_right_value : Int) (b_v_right_left : Int) (b_v_right_right : Int) ,
forall (PreH1 : (INT_MIN <= b_v_right_key)) (PreH2 : (b_v_right_key <= INT_MAX)) (PreH3 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH4 : (b_v_right ≠ (0 : Int))) (PreH5 : (b_v_left = (0 : Int))) (PreH6 : (b_v_right ≠ (0 : Int))) (PreH7 : (b_v_key >= x)) (PreH8 : (x >= b_v_key)) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH12 : (b_v ≠ (0 : Int))) (PreH13 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH14 : (INT_MIN <= x)) (PreH15 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v_right))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0_2)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0_2)
  ** (store_tree b_v_left b_v l0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (0 : Int) (tree_delete (x) (tr)))
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) (l0_2 : tree) (r0_2 : tree) (b_v_right_key : Int) (b_v_right_value : Int) (b_v_right_left : Int) (b_v_right_right : Int) ,
forall (PreH1 : (b_v_right_value <= INT_MAX)) (PreH2 : (b_v_right_value >= INT_MIN)) (PreH3 : (b_v_right_key >= INT_MIN)) (PreH4 : (INT_MIN <= b_v_right_key)) (PreH5 : (b_v_right_key <= INT_MAX)) (PreH6 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH7 : (b_v_right ≠ (0 : Int))) (PreH8 : (b_v_left = (0 : Int))) (PreH9 : (b_v_right ≠ (0 : Int))) (PreH10 : (b_v_key >= x)) (PreH11 : (x >= b_v_key)) (PreH12 : (INT_MIN <= b_v_key)) (PreH13 : (b_v_key <= INT_MAX)) (PreH14 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH15 : (b_v ≠ (0 : Int))) (PreH16 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH17 : (INT_MIN <= x)) (PreH18 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v_right))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0_2)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0_2)
  ** (store_tree b_v_left b_v l0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (0 : Int) (tree_delete (x) (tr)))
)

noncomputable def Delete_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) (l0_2 : tree) (r0_2 : tree) (b_v_left_key : Int) (b_v_left_value : Int) (b_v_left_left : Int) (b_v_left_right : Int) ,
forall (PreH1 : (INT_MIN <= b_v_left_key)) (PreH2 : (b_v_left_key <= INT_MAX)) (PreH3 : (l0 = (make_tree (l0_2) (b_v_left_key) (b_v_left_value) (r0_2)))) (PreH4 : (b_v_left ≠ (0 : Int))) (PreH5 : (b_v_right = (0 : Int))) (PreH6 : (b_v_key >= x)) (PreH7 : (x >= b_v_key)) (PreH8 : (INT_MIN <= b_v_key)) (PreH9 : (b_v_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH11 : (b_v ≠ (0 : Int))) (PreH12 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH13 : (INT_MIN <= x)) (PreH14 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v_left))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "key")) # Int |-> (b_v_left_key))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "value")) # Int |-> (b_v_left_value))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left_left))
  ** (store_tree b_v_left_left b_v_left l0_2)
  ** ((&(((b_v_left) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_left_right))
  ** (store_tree b_v_left_right b_v_left r0_2)
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (0 : Int) (tree_delete (x) (tr)))
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) (l0_2 : tree) (r0_2 : tree) (b_v_left_key : Int) (b_v_left_value : Int) (b_v_left_left : Int) (b_v_left_right : Int) ,
forall (PreH1 : (b_v_left_value <= INT_MAX)) (PreH2 : (b_v_left_value >= INT_MIN)) (PreH3 : (b_v_left_key >= INT_MIN)) (PreH4 : (INT_MIN <= b_v_left_key)) (PreH5 : (b_v_left_key <= INT_MAX)) (PreH6 : (l0 = (make_tree (l0_2) (b_v_left_key) (b_v_left_value) (r0_2)))) (PreH7 : (b_v_left ≠ (0 : Int))) (PreH8 : (b_v_right = (0 : Int))) (PreH9 : (b_v_key >= x)) (PreH10 : (x >= b_v_key)) (PreH11 : (INT_MIN <= b_v_key)) (PreH12 : (b_v_key <= INT_MAX)) (PreH13 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH14 : (b_v ≠ (0 : Int))) (PreH15 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH16 : (INT_MIN <= x)) (PreH17 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v_left))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "key")) # Int |-> (b_v_left_key))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "value")) # Int |-> (b_v_left_value))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left_left))
  ** (store_tree b_v_left_left b_v_left l0_2)
  ** ((&(((b_v_left) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_left_right))
  ** (store_tree b_v_left_right b_v_left r0_2)
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (0 : Int) (tree_delete (x) (tr)))
)

noncomputable def Delete_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_left = (0 : Int))) (PreH2 : (b_v_right = (0 : Int))) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (b_v ≠ (0 : Int))) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (0 : Int) (tree_delete (x) (tr)))
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_left = (0 : Int))) (PreH2 : (b_v_right = (0 : Int))) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (b_v ≠ (0 : Int))) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (store_tree b_v_2 (0 : Int) (tree_delete (x) (tr)))
)

noncomputable def Delete_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) ,
forall (PreH1 : (b_v ≠ (0 : Int))) (PreH2 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) ,
  (store_ptb b_2 b fa (0 : Int) pt0)
  ** ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v fa tr0)
|--
  “ (b_v ≠ (0 : Int)) ” &&
  “ (b_v ≠ (0 : Int)) ” &&
  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  ((b_2) # Ptr |-> (b_v))
  ** (store_tree b_v fa tr0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)

noncomputable def Delete_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_left ≠ (0 : Int))) (PreH2 : (b_v_right = (0 : Int))) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (b_v ≠ (0 : Int))) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  “ (b_v_left ≠ (0 : Int)) ” &&
  “ (b_v_left ≠ (0 : Int)) ” &&
  “ (b_v_right = (0 : Int)) ” &&
  “ (b_v_key >= x) ” &&
  “ (x >= b_v_key) ” &&
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ” &&
  “ (b_v ≠ (0 : Int)) ” &&
  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)

noncomputable def Delete_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) (l0_2 : tree) (r0_2 : tree) (b_v_left_key : Int) (b_v_left_value : Int) (b_v_left_left : Int) (b_v_left_right : Int) ,
forall (PreH1 : (INT_MIN <= b_v_left_key)) (PreH2 : (b_v_left_key <= INT_MAX)) (PreH3 : (l0 = (make_tree (l0_2) (b_v_left_key) (b_v_left_value) (r0_2)))) (PreH4 : (b_v_left ≠ (0 : Int))) (PreH5 : (b_v_right = (0 : Int))) (PreH6 : (b_v_key >= x)) (PreH7 : (x >= b_v_key)) (PreH8 : (INT_MIN <= b_v_key)) (PreH9 : (b_v_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH11 : (b_v ≠ (0 : Int))) (PreH12 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH13 : (INT_MIN <= x)) (PreH14 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v_left))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "key")) # Int |-> (b_v_left_key))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "value")) # Int |-> (b_v_left_value))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left_left))
  ** (store_tree b_v_left_left b_v_left l0_2)
  ** ((&(((b_v_left) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_left_right))
  ** (store_tree b_v_left_right b_v_left r0_2)
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  “ (INT_MIN <= b_v_left_key) ” &&
  “ (b_v_left_key <= INT_MAX) ” &&
  “ (l0 = (make_tree (l0_2) (b_v_left_key) (b_v_left_value) (r0_2))) ” &&
  “ (b_v_left ≠ (0 : Int)) ” &&
  “ (b_v_right = (0 : Int)) ” &&
  “ (b_v_key >= x) ” &&
  “ (x >= b_v_key) ” &&
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ” &&
  “ (b_v ≠ (0 : Int)) ” &&
  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** ((b_2) # Ptr |-> (b_v_left))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "key")) # Int |-> (b_v_left_key))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "value")) # Int |-> (b_v_left_value))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left_left))
  ** (store_tree b_v_left_left b_v_left l0_2)
  ** ((&(((b_v_left) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_left_right))
  ** (store_tree b_v_left_right b_v_left r0_2)
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)

noncomputable def Delete_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_left = (0 : Int))) (PreH2 : (b_v_right = (0 : Int))) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (b_v ≠ (0 : Int))) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v_left))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  “ (b_v_left = (0 : Int)) ” &&
  “ (b_v_right = (0 : Int)) ” &&
  “ (b_v_key >= x) ” &&
  “ (x >= b_v_key) ” &&
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ” &&
  “ (b_v ≠ (0 : Int)) ” &&
  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** ((b_2) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)

noncomputable def Delete_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_right ≠ (0 : Int))) (PreH2 : (b_v_left = (0 : Int))) (PreH3 : (b_v_right ≠ (0 : Int))) (PreH4 : (b_v_key >= x)) (PreH5 : (x >= b_v_key)) (PreH6 : (INT_MIN <= b_v_key)) (PreH7 : (b_v_key <= INT_MAX)) (PreH8 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH9 : (b_v ≠ (0 : Int))) (PreH10 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH11 : (INT_MIN <= x)) (PreH12 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  “ (b_v_right ≠ (0 : Int)) ” &&
  “ (b_v_right ≠ (0 : Int)) ” &&
  “ (b_v_left = (0 : Int)) ” &&
  “ (b_v_right ≠ (0 : Int)) ” &&
  “ (b_v_key >= x) ” &&
  “ (x >= b_v_key) ” &&
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ” &&
  “ (b_v ≠ (0 : Int)) ” &&
  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)

noncomputable def Delete_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) (l0_2 : tree) (r0_2 : tree) (b_v_right_key : Int) (b_v_right_value : Int) (b_v_right_left : Int) (b_v_right_right : Int) ,
forall (PreH1 : (INT_MIN <= b_v_right_key)) (PreH2 : (b_v_right_key <= INT_MAX)) (PreH3 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH4 : (b_v_right ≠ (0 : Int))) (PreH5 : (b_v_left = (0 : Int))) (PreH6 : (b_v_right ≠ (0 : Int))) (PreH7 : (b_v_key >= x)) (PreH8 : (x >= b_v_key)) (PreH9 : (INT_MIN <= b_v_key)) (PreH10 : (b_v_key <= INT_MAX)) (PreH11 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH12 : (b_v ≠ (0 : Int))) (PreH13 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH14 : (INT_MIN <= x)) (PreH15 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v_right))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0_2)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0_2)
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  “ (INT_MIN <= b_v_right_key) ” &&
  “ (b_v_right_key <= INT_MAX) ” &&
  “ (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2))) ” &&
  “ (b_v_right ≠ (0 : Int)) ” &&
  “ (b_v_left = (0 : Int)) ” &&
  “ (b_v_right ≠ (0 : Int)) ” &&
  “ (b_v_key >= x) ” &&
  “ (x >= b_v_key) ” &&
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ” &&
  “ (b_v ≠ (0 : Int)) ” &&
  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** ((b_2) # Ptr |-> (b_v_right))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0_2)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0_2)
  ** (store_tree b_v_left b_v l0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)

noncomputable def Delete_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_left ≠ (0 : Int))) (PreH2 : (b_v_right ≠ (0 : Int))) (PreH3 : (b_v_key >= x)) (PreH4 : (x >= b_v_key)) (PreH5 : (INT_MIN <= b_v_key)) (PreH6 : (b_v_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH8 : (b_v ≠ (0 : Int))) (PreH9 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH10 : (INT_MIN <= x)) (PreH11 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  “ (b_v_right ≠ (0 : Int)) ” &&
  “ (b_v_left ≠ (0 : Int)) ” &&
  “ (b_v_right ≠ (0 : Int)) ” &&
  “ (b_v_key >= x) ” &&
  “ (x >= b_v_key) ” &&
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ” &&
  “ (b_v ≠ (0 : Int)) ” &&
  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)

noncomputable def Delete_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (pt0 : partial_tree) (tr0 : tree) (fa : Int) (b_2 : Int) (b_v : Int) (l0 : tree) (r0 : tree) (b_v_key : Int) (b_v_value : Int) (b_v_left : Int) (b_v_right : Int) (l0_2 : tree) (r0_2 : tree) (b_v_right_key : Int) (b_v_right_value : Int) (b_v_right_left : Int) (b_v_right_right : Int) ,
forall (PreH1 : (INT_MIN <= b_v_right_key)) (PreH2 : (b_v_right_key <= INT_MAX)) (PreH3 : (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))) (PreH4 : (b_v_left ≠ (0 : Int))) (PreH5 : (b_v_right ≠ (0 : Int))) (PreH6 : (b_v_key >= x)) (PreH7 : (x >= b_v_key)) (PreH8 : (INT_MIN <= b_v_key)) (PreH9 : (b_v_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0)))) (PreH11 : (b_v ≠ (0 : Int))) (PreH12 : ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr)))) (PreH13 : (INT_MIN <= x)) (PreH14 : (x <= INT_MAX)) ,
  ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (b_v))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0_2)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0_2)
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)
|--
  “ (b_v ≠ (0 : Int)) ” &&
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (b_v_right ≠ (0 : Int)) ” &&
  “ (INT_MIN <= b_v_right_key) ” &&
  “ (b_v_right_key <= INT_MAX) ” &&
  “ (r0 = (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2))) ” &&
  “ (b_v_left ≠ (0 : Int)) ” &&
  “ (b_v_right ≠ (0 : Int)) ” &&
  “ (b_v_key >= x) ” &&
  “ (x >= b_v_key) ” &&
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ” &&
  “ (b_v ≠ (0 : Int)) ” &&
  “ ((combine_tree (pt0) ((tree_delete (x) (tr0)))) = (tree_delete (x) (tr))) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v (make_tree (l0_2) (b_v_right_key) (b_v_right_value) (r0_2)))
  ** ((b_2) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** (store_ptb b_2 b fa (0 : Int) pt0)

noncomputable def Delete_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (tr0 : tree) (b : Int) (b_v : Int) (fa : Int) ,
forall (PreH1 : (b_v ≠ (0 : Int))) ,
  ((b) # Ptr |-> (b_v))
  ** (store_tree b_v fa tr0)
|--
  EX l0 : tree, EX r0 : tree, EX b_v_key : Int, EX b_v_value : Int, EX b_v_left : Int, EX b_v_right : Int,
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  ((b) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
) ∨
(
forall (tr : tree) (tr0 : tree) (b_v : Int) (fa : Int) ,
forall (PreH1 : (b_v ≠ (0 : Int))) ,
  (store_tree b_v fa tr0)
|--
  EX l0 : tree, EX r0 : tree, EX b_v_key : Int, EX b_v_value : Int, EX b_v_left : Int, EX b_v_right : Int,
  “ (INT_MIN <= b_v_key) ” &&
  “ (b_v_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_key) (b_v_value) (r0))) ”
  &&  ((&(((b_v) # struct "tree") ->ₛ "key")) # Int |-> (b_v_key))
  ** ((&(((b_v) # struct "tree") ->ₛ "father")) # Ptr |-> (fa))
  ** ((&(((b_v) # struct "tree") ->ₛ "value")) # Int |-> (b_v_value))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v l0)
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v r0)
)

noncomputable def Delete_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (tr0 : tree) (b : Int) (b_v : Int) (b_v_left : Int) ,
forall (PreH1 : (b_v_left ≠ (0 : Int))) ,
  ((b) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** (store_tree b_v_left b_v tr0)
|--
  EX l0 : tree, EX r0 : tree, EX b_v_left_key : Int, EX b_v_left_value : Int, EX b_v_left_left : Int, EX b_v_left_right : Int,
  “ (INT_MIN <= b_v_left_key) ” &&
  “ (b_v_left_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_left_key) (b_v_left_value) (r0))) ”
  &&  ((b) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "key")) # Int |-> (b_v_left_key))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "father")) # Ptr |-> (b_v))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "value")) # Int |-> (b_v_left_value))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left_left))
  ** (store_tree b_v_left_left b_v_left l0)
  ** ((&(((b_v_left) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_left_right))
  ** (store_tree b_v_left_right b_v_left r0)
) ∨
(
forall (tr : tree) (tr0 : tree) (b_v : Int) (b_v_left : Int) ,
forall (PreH1 : (b_v_left ≠ (0 : Int))) ,
  (store_tree b_v_left b_v tr0)
|--
  EX l0 : tree, EX r0 : tree, EX b_v_left_key : Int, EX b_v_left_value : Int, EX b_v_left_left : Int, EX b_v_left_right : Int,
  “ (INT_MIN <= b_v_left_key) ” &&
  “ (b_v_left_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_left_key) (b_v_left_value) (r0))) ”
  &&  ((&(((b_v_left) # struct "tree") ->ₛ "key")) # Int |-> (b_v_left_key))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "father")) # Ptr |-> (b_v))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "value")) # Int |-> (b_v_left_value))
  ** ((&(((b_v_left) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_left_left))
  ** (store_tree b_v_left_left b_v_left l0)
  ** ((&(((b_v_left) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_left_right))
  ** (store_tree b_v_left_right b_v_left r0)
)

noncomputable def Delete_which_implies_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (tr0 : tree) (b : Int) (b_v : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_right ≠ (0 : Int))) ,
  ((b) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v tr0)
|--
  EX l0 : tree, EX r0 : tree, EX b_v_right_key : Int, EX b_v_right_value : Int, EX b_v_right_left : Int, EX b_v_right_right : Int,
  “ (INT_MIN <= b_v_right_key) ” &&
  “ (b_v_right_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0))) ”
  &&  ((b) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (b_v))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0)
) ∨
(
forall (tr : tree) (tr0 : tree) (b_v : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_right ≠ (0 : Int))) ,
  (store_tree b_v_right b_v tr0)
|--
  EX l0 : tree, EX r0 : tree, EX b_v_right_key : Int, EX b_v_right_value : Int, EX b_v_right_left : Int, EX b_v_right_right : Int,
  “ (INT_MIN <= b_v_right_key) ” &&
  “ (b_v_right_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0))) ”
  &&  ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (b_v))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0)
)

noncomputable def Delete_which_implies_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (tr0 : tree) (b : Int) (b_v : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_right ≠ (0 : Int))) ,
  ((b) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** (store_tree b_v_right b_v tr0)
|--
  EX l0 : tree, EX r0 : tree, EX b_v_right_key : Int, EX b_v_right_value : Int, EX b_v_right_left : Int, EX b_v_right_right : Int,
  “ (INT_MIN <= b_v_right_key) ” &&
  “ (b_v_right_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0))) ”
  &&  ((b) # Ptr |-> (b_v))
  ** ((&(((b_v) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (b_v))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0)
) ∨
(
forall (tr : tree) (tr0 : tree) (b_v : Int) (b_v_right : Int) ,
forall (PreH1 : (b_v_right ≠ (0 : Int))) ,
  (store_tree b_v_right b_v tr0)
|--
  EX l0 : tree, EX r0 : tree, EX b_v_right_key : Int, EX b_v_right_value : Int, EX b_v_right_left : Int, EX b_v_right_right : Int,
  “ (INT_MIN <= b_v_right_key) ” &&
  “ (b_v_right_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_v_right_key) (b_v_right_value) (r0))) ”
  &&  ((&(((b_v_right) # struct "tree") ->ₛ "key")) # Int |-> (b_v_right_key))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "father")) # Ptr |-> (b_v))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "value")) # Int |-> (b_v_right_value))
  ** ((&(((b_v_right) # struct "tree") ->ₛ "left")) # Ptr |-> (b_v_right_left))
  ** (store_tree b_v_right_left b_v_right l0)
  ** ((&(((b_v_right) # struct "tree") ->ₛ "right")) # Ptr |-> (b_v_right_right))
  ** (store_tree b_v_right_right b_v_right r0)
)

noncomputable def Delete_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : mapping) (b : Int) (x : Int) ,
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
  ** (store_tree b_v_3 (0 : Int) tr))
  **
  (  (EX b_v_4 : Int,
  ((b) # Ptr |-> (b_v_4))
  ** (store_tree b_v_4 (0 : Int) (tree_delete (x) (tr))))
  -*
  (EX b_v_2 : Int,
  ((b) # Ptr |-> (b_v_2))
  ** (Bst.store_map b_v_2 (map_delete (x) (m)))))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_replace_min_safety_wit_1 : replace_min_safety_wit_1 (programVariables := programVariables)
  proof_of_replace_min_safety_wit_2 : replace_min_safety_wit_2 (programVariables := programVariables)
  proof_of_replace_min_safety_wit_3 : replace_min_safety_wit_3 (programVariables := programVariables)
  proof_of_replace_min_partial_solve_wit_1 : replace_min_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_replace_min_partial_solve_wit_2 : replace_min_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_replace_min_partial_solve_wit_3 : replace_min_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_replace_min_partial_solve_wit_4 : replace_min_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_Delete_safety_wit_1 : Delete_safety_wit_1 (programVariables := programVariables)
  proof_of_Delete_safety_wit_2 : Delete_safety_wit_2 (programVariables := programVariables)
  proof_of_Delete_safety_wit_3 : Delete_safety_wit_3 (programVariables := programVariables)
  proof_of_Delete_safety_wit_4 : Delete_safety_wit_4 (programVariables := programVariables)
  proof_of_Delete_safety_wit_5 : Delete_safety_wit_5 (programVariables := programVariables)
  proof_of_Delete_safety_wit_6 : Delete_safety_wit_6 (programVariables := programVariables)
  proof_of_Delete_safety_wit_7 : Delete_safety_wit_7 (programVariables := programVariables)
  proof_of_Delete_safety_wit_8 : Delete_safety_wit_8 (programVariables := programVariables)
  proof_of_Delete_partial_solve_wit_1 : Delete_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_Delete_partial_solve_wit_2 : Delete_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_Delete_partial_solve_wit_3 : Delete_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_Delete_partial_solve_wit_4 : Delete_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_Delete_partial_solve_wit_5 : Delete_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_Delete_partial_solve_wit_6 : Delete_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_Delete_partial_solve_wit_7 : Delete_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_Delete_partial_solve_wit_8 : Delete_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_replace_min_entail_wit_1 : replace_min_entail_wit_1 (programVariables := programVariables)
  proof_of_replace_min_entail_wit_2 : replace_min_entail_wit_2 (programVariables := programVariables)
  proof_of_replace_min_return_wit_1 : replace_min_return_wit_1 (programVariables := programVariables)
  proof_of_replace_min_return_wit_2 : replace_min_return_wit_2 (programVariables := programVariables)
  proof_of_replace_min_which_implies_wit_1 : replace_min_which_implies_wit_1 (programVariables := programVariables)
  proof_of_replace_min_which_implies_wit_2 : replace_min_which_implies_wit_2 (programVariables := programVariables)
  proof_of_Delete_entail_wit_1 : Delete_entail_wit_1 (programVariables := programVariables)
  proof_of_Delete_entail_wit_2_1 : Delete_entail_wit_2_1 (programVariables := programVariables)
  proof_of_Delete_entail_wit_2_2 : Delete_entail_wit_2_2 (programVariables := programVariables)
  proof_of_Delete_return_wit_1 : Delete_return_wit_1 (programVariables := programVariables)
  proof_of_Delete_return_wit_2 : Delete_return_wit_2 (programVariables := programVariables)
  proof_of_Delete_return_wit_3 : Delete_return_wit_3 (programVariables := programVariables)
  proof_of_Delete_return_wit_4 : Delete_return_wit_4 (programVariables := programVariables)
  proof_of_Delete_return_wit_5 : Delete_return_wit_5 (programVariables := programVariables)
  proof_of_Delete_which_implies_wit_1 : Delete_which_implies_wit_1 (programVariables := programVariables)
  proof_of_Delete_which_implies_wit_2 : Delete_which_implies_wit_2 (programVariables := programVariables)
  proof_of_Delete_which_implies_wit_3 : Delete_which_implies_wit_3 (programVariables := programVariables)
  proof_of_Delete_which_implies_wit_4 : Delete_which_implies_wit_4 (programVariables := programVariables)
  proof_of_Delete_low_level_spec_entail_high_level_spec : Delete_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.QCP_demos_human.bst_fp_delete_goal
