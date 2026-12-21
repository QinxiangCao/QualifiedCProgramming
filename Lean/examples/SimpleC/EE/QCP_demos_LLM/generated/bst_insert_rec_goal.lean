import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program
import SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program_spec
import SimpleC.EE.QCP_demos_LLM.generated.bst_def_h_program
import SimpleC.EE.QCP_demos_LLM.bst_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program
open SimpleC.EE.QCP_demos_LLM.generated.bst_def_h_program
open SimpleC.EE.QCP_demos_LLM.Bst
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance bst_insert_rec_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (value : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x <= INT_MAX)) ,
  ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (store_tree b tr)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (b = (0 : Int))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) ,
  ((&(((retval) # struct "tree") ->ₛ "key")) # Int |-> (x))
  ** ((&(((retval) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((retval) # struct "tree") ->ₛ "left")) # Ptr |->_)
  ** ((&(((retval) # struct "tree") ->ₛ "right")) # Ptr |->_)
  ** ((( &( "b" ) )) # Ptr |-> (retval))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (store_tree b tr)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (b = (0 : Int))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) ,
  ((&(((retval) # struct "tree") ->ₛ "key")) # Int |-> (x))
  ** ((&(((retval) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((retval) # struct "tree") ->ₛ "left")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "tree") ->ₛ "right")) # Ptr |->_)
  ** ((( &( "b" ) )) # Ptr |-> (retval))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (store_tree b tr)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insert_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) ,
forall (PreH1 : (b ≠ (0 : Int))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) ,
  (store_tree b tr)
|--
  EX tr0 : tree, EX l0 : tree, EX r0 : tree, EX b_key : Int, EX b_value : Int, EX b_left : Int, EX b_right : Int,
  “ (b ≠ (0 : Int)) ” &&
  “ (tr = tr0) ” &&
  “ (INT_MIN <= b_key) ” &&
  “ (b_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_key) (b_value) (r0))) ”
  &&  ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (b_value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
) ∨
(
forall (tr : tree) (b : Int) (x : Int) ,
forall (PreH1 : (b ≠ (0 : Int))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) ,
  (store_tree b tr)
|--
  EX l0 : tree, EX r0 : tree, EX b_key : Int, EX b_value : Int, EX b_left : Int, EX b_right : Int,
  “ (b ≠ (0 : Int)) ” &&
  “ (tr = (make_tree (l0) (b_key) (b_value) (r0))) ” &&
  “ (INT_MIN <= b_key) ” &&
  “ (b_key <= INT_MAX) ”
  &&  ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (b_value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
)

noncomputable def insert_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (b_right : Int) ,
forall (PreH1 : (b_key >= x)) (PreH2 : (x >= b_key)) (PreH3 : (b ≠ (0 : Int))) (PreH4 : (tr = tr0)) (PreH5 : (INT_MIN <= b_key)) (PreH6 : (b_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  (store_tree b (tree_insert (x) (value) (tr)))
) ∨
(
forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (b_right : Int) ,
forall (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key >= x)) (PreH5 : (x >= b_key)) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (tr = tr0)) (PreH8 : (INT_MIN <= b_key)) (PreH9 : (b_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  (store_tree b (tree_insert (x) (value) (tr)))
)

noncomputable def insert_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (b_right : Int) ,
forall (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key >= x)) (PreH5 : (x >= b_key)) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (tr = tr0)) (PreH8 : (INT_MIN <= b_key)) (PreH9 : (b_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  (store_tree b (tree_insert (x) (value) (tr)))

noncomputable def insert_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (retval : Int) ,
forall (PreH1 : (b_key < x)) (PreH2 : (x >= b_key)) (PreH3 : (b ≠ (0 : Int))) (PreH4 : (tr = tr0)) (PreH5 : (INT_MIN <= b_key)) (PreH6 : (b_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  (store_tree retval (tree_insert (x) (value) (r0)))
  ** ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (b_value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (retval))
|--
  (store_tree b (tree_insert (x) (value) (tr)))
) ∨
(
forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (retval : Int) ,
forall (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key < x)) (PreH5 : (x >= b_key)) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (tr = tr0)) (PreH8 : (INT_MIN <= b_key)) (PreH9 : (b_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  (store_tree retval (tree_insert (x) (value) (r0)))
  ** ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (b_value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (retval))
|--
  (store_tree b (tree_insert (x) (value) (tr)))
)

noncomputable def insert_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (retval : Int) ,
forall (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (b_key < x)) (PreH5 : (x >= b_key)) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (tr = tr0)) (PreH8 : (INT_MIN <= b_key)) (PreH9 : (b_key <= INT_MAX)) (PreH10 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  (store_tree retval (tree_insert (x) (value) (r0)))
  ** ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (b_value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (retval))
|--
  (store_tree b (tree_insert (x) (value) (tr)))

noncomputable def insert_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_right : Int) (retval : Int) ,
forall (PreH1 : (x < b_key)) (PreH2 : (b ≠ (0 : Int))) (PreH3 : (tr = tr0)) (PreH4 : (INT_MIN <= b_key)) (PreH5 : (b_key <= INT_MAX)) (PreH6 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  (store_tree retval (tree_insert (x) (value) (l0)))
  ** ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (b_value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (retval))
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  (store_tree b (tree_insert (x) (value) (tr)))
) ∨
(
forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_right : Int) (retval : Int) ,
forall (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (x < b_key)) (PreH5 : (b ≠ (0 : Int))) (PreH6 : (tr = tr0)) (PreH7 : (INT_MIN <= b_key)) (PreH8 : (b_key <= INT_MAX)) (PreH9 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  (store_tree retval (tree_insert (x) (value) (l0)))
  ** ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (b_value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (retval))
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  (store_tree b (tree_insert (x) (value) (tr)))
)

noncomputable def insert_return_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_right : Int) (retval : Int) ,
forall (PreH1 : (b_value <= INT_MAX)) (PreH2 : (b_value >= INT_MIN)) (PreH3 : (b_key >= INT_MIN)) (PreH4 : (x < b_key)) (PreH5 : (b ≠ (0 : Int))) (PreH6 : (tr = tr0)) (PreH7 : (INT_MIN <= b_key)) (PreH8 : (b_key <= INT_MAX)) (PreH9 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  (store_tree retval (tree_insert (x) (value) (l0)))
  ** ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (b_value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (retval))
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  (store_tree b (tree_insert (x) (value) (tr)))

noncomputable def insert_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (tr : tree) (b : Int) (x : Int) (value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (b = (0 : Int))) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) ,
  ((&(((retval) # struct "tree") ->ₛ "key")) # Int |-> (x))
  ** ((&(((retval) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((retval) # struct "tree") ->ₛ "left")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "tree") ->ₛ "right")) # Ptr |-> ((0 : Int)))
  ** (store_tree b tr)
|--
  (store_tree retval (tree_insert (x) (value) (tr)))
) ∨
(
forall (tr : tree) (b : Int) (x : Int) (value : Int) (retval : Int) ,
forall (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (b = (0 : Int))) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)) ,
  ((&(((retval) # struct "tree") ->ₛ "key")) # Int |-> (x))
  ** ((&(((retval) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((retval) # struct "tree") ->ₛ "left")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "tree") ->ₛ "right")) # Ptr |-> ((0 : Int)))
  ** (store_tree b tr)
|--
  (store_tree retval (tree_insert (x) (value) (tr)))
)

noncomputable def insert_return_wit_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) (value : Int) (retval : Int) ,
forall (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (x >= INT_MIN)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (b = (0 : Int))) (PreH6 : (INT_MIN <= x)) (PreH7 : (x <= INT_MAX)) ,
  ((&(((retval) # struct "tree") ->ₛ "key")) # Int |-> (x))
  ** ((&(((retval) # struct "tree") ->ₛ "value")) # Int |-> (value))
  ** ((&(((retval) # struct "tree") ->ₛ "left")) # Ptr |-> ((0 : Int)))
  ** ((&(((retval) # struct "tree") ->ₛ "right")) # Ptr |-> ((0 : Int)))
  ** (store_tree b tr)
|--
  (store_tree retval (tree_insert (x) (value) (tr)))

noncomputable def insert_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (b : Int) (x : Int) ,
forall (PreH1 : (b = (0 : Int))) (PreH2 : (INT_MIN <= x)) (PreH3 : (x <= INT_MAX)) ,
  (store_tree b tr)
|--
  “ (b = (0 : Int)) ” &&
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  (store_tree b tr)

noncomputable def insert_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (b_right : Int) ,
forall (PreH1 : (x < b_key)) (PreH2 : (b ≠ (0 : Int))) (PreH3 : (tr = tr0)) (PreH4 : (INT_MIN <= b_key)) (PreH5 : (b_key <= INT_MAX)) (PreH6 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (b_value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  “ (INT_MIN <= x) ”

noncomputable def insert_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (x : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (b_right : Int) ,
forall (PreH1 : (x < b_key)) (PreH2 : (b ≠ (0 : Int))) (PreH3 : (tr = tr0)) (PreH4 : (INT_MIN <= b_key)) (PreH5 : (b_key <= INT_MAX)) (PreH6 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (b_value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ (x < b_key) ” &&
  “ (b ≠ (0 : Int)) ” &&
  “ (tr = tr0) ” &&
  “ (INT_MIN <= b_key) ” &&
  “ (b_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_key) (b_value) (r0))) ”
  &&  (store_tree b_left l0)
  ** ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (b_value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (b_left))
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)

noncomputable def insert_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  insert_partial_solve_wit_2_pure (programVariables := programVariables) -> insert_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def insert_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (x : Int) (value : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (b_right : Int) ,
forall (PreH1 : (b_key < x)) (PreH2 : (x >= b_key)) (PreH3 : (b ≠ (0 : Int))) (PreH4 : (tr = tr0)) (PreH5 : (INT_MIN <= b_key)) (PreH6 : (b_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (b_value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  “ (x <= INT_MAX) ”

noncomputable def insert_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (tr : tree) (x : Int) (tr0 : tree) (l0 : tree) (r0 : tree) (b : Int) (b_key : Int) (b_value : Int) (b_left : Int) (b_right : Int) ,
forall (PreH1 : (b_key < x)) (PreH2 : (x >= b_key)) (PreH3 : (b ≠ (0 : Int))) (PreH4 : (tr = tr0)) (PreH5 : (INT_MIN <= b_key)) (PreH6 : (b_key <= INT_MAX)) (PreH7 : (tr0 = (make_tree (l0) (b_key) (b_value) (r0)))) ,
  ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (b_value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (b_right))
  ** (store_tree b_right r0)
|--
  “ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ” &&
  “ (b_key < x) ” &&
  “ (x >= b_key) ” &&
  “ (b ≠ (0 : Int)) ” &&
  “ (tr = tr0) ” &&
  “ (INT_MIN <= b_key) ” &&
  “ (b_key <= INT_MAX) ” &&
  “ (tr0 = (make_tree (l0) (b_key) (b_value) (r0))) ”
  &&  (store_tree b_right r0)
  ** ((&(((b) # struct "tree") ->ₛ "key")) # Int |-> (b_key))
  ** ((&(((b) # struct "tree") ->ₛ "value")) # Int |-> (b_value))
  ** ((&(((b) # struct "tree") ->ₛ "left")) # Ptr |-> (b_left))
  ** (store_tree b_left l0)
  ** ((&(((b) # struct "tree") ->ₛ "right")) # Ptr |-> (b_right))

noncomputable def insert_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  insert_partial_solve_wit_3_pure (programVariables := programVariables) -> insert_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def insert_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (m : mapping) (b : Int) (x : Int) (value : Int) ,
  (“ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  (Bst.store_map b m))
|--
  EX tr : tree,
  (“ (INT_MIN <= x) ” &&
  “ (x <= INT_MAX) ”
  &&  (store_tree b tr))
  **
  (ALL retval : Int,
  ((store_tree retval (tree_insert (x) (value) (tr))))
  -*
  ((Bst.store_map retval (map_insert (x) (value) (m)))))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_insert_safety_wit_1 : insert_safety_wit_1 (programVariables := programVariables)
  proof_of_insert_safety_wit_2 : insert_safety_wit_2 (programVariables := programVariables)
  proof_of_insert_safety_wit_3 : insert_safety_wit_3 (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_1 : insert_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_2_pure : insert_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_2 : insert_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_3_pure : insert_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_insert_partial_solve_wit_3 : insert_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_insert_entail_wit_1 : insert_entail_wit_1 (programVariables := programVariables)
  proof_of_insert_return_wit_1 : insert_return_wit_1 (programVariables := programVariables)
  proof_of_insert_return_wit_2 : insert_return_wit_2 (programVariables := programVariables)
  proof_of_insert_return_wit_3 : insert_return_wit_3 (programVariables := programVariables)
  proof_of_insert_return_wit_4 : insert_return_wit_4 (programVariables := programVariables)
  proof_of_insert_low_level_spec_entail_high_level_spec : insert_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.bst_insert_rec_goal
