import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.sll_c_program
import SimpleC.EE.QCP_demos_human.sll_c_program_spec
import SimpleC.EE.QCP_demos_human.sll_def_h_program
import SimpleC.EE.QCP_demos_LLM.sll_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.sll_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.sll_c_program
open SimpleC.EE.QCP_demos_human.sll_def_h_program
open SimpleC.EE.QCP_demos_LLM
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance sll_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def length_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  ((( &( "n" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (sll p l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def length_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (p : Int) (l1 : (List Int)) (l2 : (List Int)) (n : Int) (p_2 : Int) (l3 : (List Int)) (p_data : Int) (p_next : Int) ,
forall (PreH1 : (l2 = (p_data :: l3))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (n = ((@Zlength Int) (l1)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH5 : (p_2 ≠ (0 : Int))) ,
  ((( &( "p" ) )) # Ptr |-> (p_2))
  ** ((&(((p_2) # struct "list") ->ₛ "data")) # Int |-> (p_data))
  ** ((&(((p_2) # struct "list") ->ₛ "next")) # Ptr |-> (p_next))
  ** (sll p_next l3)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (sllseg p p_2 l1)
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”
) ∨
(
forall (l : (List Int)) (p : Int) (l1 : (List Int)) (l2 : (List Int)) (n : Int) (p_2 : Int) (l3 : (List Int)) (p_data : Int) (p_next : Int) ,
forall (PreH1 : (l2 = (p_data :: l3))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (n = ((@Zlength Int) (l1)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH5 : (p_2 ≠ (0 : Int))) ,
  ((( &( "p" ) )) # Ptr |-> (p_2))
  ** ((&(((p_2) # struct "list") ->ₛ "data")) # Int |-> (p_data))
  ** ((&(((p_2) # struct "list") ->ₛ "next")) # Ptr |-> (p_next))
  ** (sll p_next l3)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (sllseg p p_2 l1)
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”
)

noncomputable def length_safety_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) (l1 : (List Int)) (l2 : (List Int)) (n : Int) (p_2 : Int) (l3 : (List Int)) (p_data : Int) (p_next : Int) ,
forall (PreH1 : (l2 = (p_data :: l3))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (n = ((@Zlength Int) (l1)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH5 : (p_2 ≠ (0 : Int))) ,
  ((( &( "p" ) )) # Ptr |-> (p_2))
  ** ((&(((p_2) # struct "list") ->ₛ "data")) # Int |-> (p_data))
  ** ((&(((p_2) # struct "list") ->ₛ "next")) # Ptr |-> (p_next))
  ** (sll p_next l3)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (sllseg p p_2 l1)
|--
  “ ((n + 1) <= INT_MAX) ”

noncomputable def length_safety_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) (l1 : (List Int)) (l2 : (List Int)) (n : Int) (p_2 : Int) (l3 : (List Int)) (p_data : Int) (p_next : Int) ,
forall (PreH1 : (l2 = (p_data :: l3))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (n = ((@Zlength Int) (l1)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH5 : (p_2 ≠ (0 : Int))) ,
  ((( &( "p" ) )) # Ptr |-> (p_2))
  ** ((&(((p_2) # struct "list") ->ₛ "data")) # Int |-> (p_data))
  ** ((&(((p_2) # struct "list") ->ₛ "next")) # Ptr |-> (p_next))
  ** (sll p_next l3)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (sllseg p p_2 l1)
|--
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def length_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) (l1 : (List Int)) (l2 : (List Int)) (n : Int) (p_2 : Int) (l3 : (List Int)) (p_data : Int) (p_next : Int) ,
forall (PreH1 : (l2 = (p_data :: l3))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (n = ((@Zlength Int) (l1)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH5 : (p_2 ≠ (0 : Int))) ,
  ((( &( "p" ) )) # Ptr |-> (p_2))
  ** ((&(((p_2) # struct "list") ->ₛ "data")) # Int |-> (p_data))
  ** ((&(((p_2) # struct "list") ->ₛ "next")) # Ptr |-> (p_next))
  ** (sll p_next l3)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (sllseg p p_2 l1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def length_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (p : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  (sll p l)
|--
  EX l1 : (List Int), EX l2 : (List Int),
  “ (l = (l1 ++ l2)) ” &&
  “ ((0 : Int) = ((@Zlength Int) (l1))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ”
  &&  (sllseg p p l1)
  ** (sll p l2)
) ∨
(
forall (l : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ” &&
  “ (l = ((@List.nil Int) ++ l)) ”
  &&  emp
)

noncomputable def length_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  ((0 : Int) = ((@Zlength Int) ((@List.nil Int))))

noncomputable def length_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  (l = ((@List.nil Int) ++ l))

noncomputable def length_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (p : Int) (l1 : (List Int)) (l2 : (List Int)) (n : Int) (p_2 : Int) (l3 : (List Int)) (p_data : Int) (p_next : Int) ,
forall (PreH1 : (l2 = (p_data :: l3))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (n = ((@Zlength Int) (l1)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH5 : (p_2 ≠ (0 : Int))) ,
  ((&(((p_2) # struct "list") ->ₛ "data")) # Int |-> (p_data))
  ** ((&(((p_2) # struct "list") ->ₛ "next")) # Ptr |-> (p_next))
  ** (sll p_next l3)
  ** (sllseg p p_2 l1)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int),
  “ (l = (l1_2 ++ l2_2)) ” &&
  “ ((n + 1) = ((@Zlength Int) (l1_2))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ”
  &&  (sllseg p p_next l1_2)
  ** (sll p_next l2_2)
) ∨
(
forall (l : (List Int)) (p : Int) (l1 : (List Int)) (l2 : (List Int)) (n : Int) (p_2 : Int) (l3 : (List Int)) (p_data : Int) (p_next : Int) ,
forall (PreH1 : (p_data <= INT_MAX)) (PreH2 : (p_data >= INT_MIN)) (PreH3 : (l2 = (p_data :: l3))) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (n = ((@Zlength Int) (l1)))) (PreH6 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH7 : (p_2 ≠ (0 : Int))) ,
  ((&(((p_2) # struct "list") ->ₛ "data")) # Int |-> (p_data))
  ** ((&(((p_2) # struct "list") ->ₛ "next")) # Ptr |-> (p_next))
  ** (sllseg p p_2 l1)
|--
  EX l1_2 : (List Int),
  “ (l = (l1_2 ++ l3)) ” &&
  “ ((n + 1) = ((@Zlength Int) (l1_2))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ”
  &&  (sllseg p p_next l1_2)
)

noncomputable def length_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (p : Int) (l1 : (List Int)) (l2 : (List Int)) (n : Int) (p_2 : Int) ,
forall (PreH1 : (l = (l1 ++ l2))) (PreH2 : (n = ((@Zlength Int) (l1)))) (PreH3 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH4 : (p_2 = (0 : Int))) ,
  (sllseg p p_2 l1)
  ** (sll p_2 l2)
|--
  “ (n = ((@Zlength Int) (l))) ”
  &&  (sll p l)
) ∨
(
forall (l : (List Int)) (p : Int) (l1 : (List Int)) (l2 : (List Int)) (n : Int) (p_2 : Int) ,
forall (PreH1 : (l = (l1 ++ l2))) (PreH2 : (n = ((@Zlength Int) (l1)))) (PreH3 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH4 : (p_2 = (0 : Int))) ,
  (sllseg p p_2 l1)
  ** (sll p_2 l2)
|--
  “ (n = ((@Zlength Int) (l))) ”
  &&  (sll p l)
)

noncomputable def length_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) (l1 : (List Int)) (l2 : (List Int)) (n : Int) (p_2 : Int) ,
forall (PreH1 : (l = (l1 ++ l2))) (PreH2 : (n = ((@Zlength Int) (l1)))) (PreH3 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH4 : (p_2 = (0 : Int))) ,
  (sllseg p p_2 l1)
  ** (sll p_2 l2)
|--
  “ (n = ((@Zlength Int) (l))) ”

noncomputable def length_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) (l1 : (List Int)) (l2 : (List Int)) (n : Int) (p_2 : Int) ,
forall (PreH1 : (l = (l1 ++ l2))) (PreH2 : (n = ((@Zlength Int) (l1)))) (PreH3 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH4 : (p_2 = (0 : Int))) ,
  (sllseg p p_2 l1)
  ** (sll p_2 l2)
|--
  (sll p l)

noncomputable def length_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) (l1 : (List Int)) (l2 : (List Int)) (n : Int) (p_2 : Int) ,
forall (PreH1 : (l = (l1 ++ l2))) (PreH2 : (n = ((@Zlength Int) (l1)))) (PreH3 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH4 : (p_2 ≠ (0 : Int))) ,
  (sllseg p p_2 l1)
  ** (sll p_2 l2)
|--
  “ (p_2 ≠ (0 : Int)) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ (n = ((@Zlength Int) (l1))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ” &&
  “ (p_2 ≠ (0 : Int)) ”
  &&  (sll p_2 l2)
  ** (sllseg p p_2 l1)

noncomputable def length_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l2 : (List Int)) (p : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) ,
  (sll p l2)
|--
  EX l3 : (List Int), EX p_data : Int, EX p_next : Int,
  “ (l2 = (p_data :: l3)) ”
  &&  ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (p_data))
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (p_next))
  ** (sll p_next l3)

noncomputable def reverse_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) ,
  ((( &( "w" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (sll p l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def reverse_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (p : Int) ,
  (sll p l)
|--
  EX l1 : (List Int), EX l2 : (List Int),
  “ (l = ((l1).reverse ++ l2)) ”
  &&  (sll (0 : Int) l1)
  ** (sll p l2)
) ∨
(
forall (l : (List Int)) ,
  TT && emp 
|--
  “ (l = (((@List.nil Int)).reverse ++ l)) ”
  &&  emp
)

noncomputable def reverse_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) ,
  (l = (((@List.nil Int)).reverse ++ l))

noncomputable def reverse_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (w : Int) (v : Int) (l2_new : (List Int)) (v_data : Int) (v_next : Int) ,
forall (PreH1 : (l2 = (v_data :: l2_new))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v ≠ (0 : Int))) ,
  ((&(((v) # struct "list") ->ₛ "data")) # Int |-> (v_data))
  ** ((&(((v) # struct "list") ->ₛ "next")) # Ptr |-> (w))
  ** (sll v_next l2_new)
  ** (sll w l1)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int),
  “ (l = ((l1_2).reverse ++ l2_2)) ”
  &&  (sll v l1_2)
  ** (sll v_next l2_2)
) ∨
(
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) (l2_new : (List Int)) (v_data : Int) ,
forall (PreH1 : (l2 = (v_data :: l2_new))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (l = (((v_data :: l1)).reverse ++ l2_new)) ”
  &&  emp
)

noncomputable def reverse_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) (l2_new : (List Int)) (v_data : Int) ,
forall (PreH1 : (l2 = (v_data :: l2_new))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v ≠ (0 : Int))) ,
  (l = (((v_data :: l1)).reverse ++ l2_new))

noncomputable def reverse_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (w : Int) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  (sll w l1)
  ** (sll v l2)
|--
  (sll w (l).reverse)
) ∨
(
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  (sll v l2)
|--
  “ (l1 = (l).reverse) ”
  &&  emp
)

noncomputable def reverse_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  (sll v l2)
|--
  “ (l1 = (l).reverse) ”

noncomputable def reverse_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  (sll v l2)
|--
  TT && emp 

noncomputable def reverse_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (w : Int) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v ≠ (0 : Int))) ,
  (sll w l1)
  ** (sll v l2)
|--
  “ (v ≠ (0 : Int)) ” &&
  “ (l = ((l1).reverse ++ l2)) ” &&
  “ (v ≠ (0 : Int)) ”
  &&  (sll v l2)
  ** (sll w l1)

noncomputable def reverse_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l2 : (List Int)) (v : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  (sll v l2)
|--
  EX l2_new : (List Int), EX v_data : Int, EX v_next : Int,
  “ (l2 = (v_data :: l2_new)) ”
  &&  ((&(((v) # struct "list") ->ₛ "data")) # Int |-> (v_data))
  ** ((&(((v) # struct "list") ->ₛ "next")) # Ptr |-> (v_next))
  ** (sll v_next l2_new)

noncomputable def reverse_alter_style1_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) ,
  ((( &( "w" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (sll p l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def reverse_alter_style1_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (p : Int) ,
  (sll p l)
|--
  EX l1 : (List Int), EX l2 : (List Int),
  “ (l = ((l1).reverse ++ l2)) ”
  &&  (sll (0 : Int) l1)
  ** (sll p l2)
) ∨
(
forall (l : (List Int)) ,
  TT && emp 
|--
  “ (l = (((@List.nil Int)).reverse ++ l)) ”
  &&  emp
)

noncomputable def reverse_alter_style1_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) ,
  (l = (((@List.nil Int)).reverse ++ l))

noncomputable def reverse_alter_style1_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (w : Int) (v : Int) (x : Int) (xs : (List Int)) (vn : Int) ,
forall (PreH1 : (l2 = (x :: xs))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v ≠ (0 : Int))) ,
  ((&(((v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((v) # struct "list") ->ₛ "next")) # Ptr |-> (w))
  ** (sll vn xs)
  ** (sll w l1)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int),
  “ (l = ((l1_2).reverse ++ l2_2)) ”
  &&  (sll v l1_2)
  ** (sll vn l2_2)
) ∨
(
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) (x : Int) (xs : (List Int)) ,
forall (PreH1 : (l2 = (x :: xs))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (l = (((x :: l1)).reverse ++ xs)) ”
  &&  emp
)

noncomputable def reverse_alter_style1_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) (x : Int) (xs : (List Int)) ,
forall (PreH1 : (l2 = (x :: xs))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v ≠ (0 : Int))) ,
  (l = (((x :: l1)).reverse ++ xs))

noncomputable def reverse_alter_style1_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (w : Int) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  (sll w l1)
  ** (sll v l2)
|--
  (sll w (l).reverse)
) ∨
(
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  (sll v l2)
|--
  “ (l1 = (l).reverse) ”
  &&  emp
)

noncomputable def reverse_alter_style1_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  (sll v l2)
|--
  “ (l1 = (l).reverse) ”

noncomputable def reverse_alter_style1_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  (sll v l2)
|--
  TT && emp 

noncomputable def reverse_alter_style1_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (w : Int) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v ≠ (0 : Int))) ,
  (sll w l1)
  ** (sll v l2)
|--
  “ (v ≠ (0 : Int)) ” &&
  “ (l = ((l1).reverse ++ l2)) ” &&
  “ (v ≠ (0 : Int)) ”
  &&  (sll v l2)
  ** (sll w l1)

noncomputable def reverse_alter_style1_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l2 : (List Int)) (v : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  (sll v l2)
|--
  EX x : Int, EX xs : (List Int), EX vn : Int,
  “ (l2 = (x :: xs)) ”
  &&  ((&(((v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((v) # struct "list") ->ₛ "next")) # Ptr |-> (vn))
  ** (sll vn xs)

noncomputable def reverse_alter_style2_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) ,
  ((( &( "w" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (sll p l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def reverse_alter_style2_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (p : Int) ,
  (sll p l)
|--
  EX l1 : (List Int), EX l2 : (List Int),
  “ (l = ((l1).reverse ++ l2)) ”
  &&  (sll (0 : Int) l1)
  ** (sll p l2)
) ∨
(
forall (l : (List Int)) ,
  TT && emp 
|--
  “ (l = (((@List.nil Int)).reverse ++ l)) ”
  &&  emp
)

noncomputable def reverse_alter_style2_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) ,
  (l = (((@List.nil Int)).reverse ++ l))

noncomputable def reverse_alter_style2_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (w_inv : Int) (v_inv : Int) (x : Int) (xs : (List Int)) (v_inv_next : Int) ,
forall (PreH1 : (l2 = (x :: xs))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v_inv ≠ (0 : Int))) ,
  ((&(((v_inv) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((v_inv) # struct "list") ->ₛ "next")) # Ptr |-> (w_inv))
  ** (sll v_inv_next xs)
  ** (sll w_inv l1)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int),
  “ (l = ((l1_2).reverse ++ l2_2)) ”
  &&  (sll v_inv l1_2)
  ** (sll v_inv_next l2_2)
) ∨
(
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v_inv : Int) (x : Int) (xs : (List Int)) ,
forall (PreH1 : (l2 = (x :: xs))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v_inv ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (l = (((x :: l1)).reverse ++ xs)) ”
  &&  emp
)

noncomputable def reverse_alter_style2_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v_inv : Int) (x : Int) (xs : (List Int)) ,
forall (PreH1 : (l2 = (x :: xs))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v_inv ≠ (0 : Int))) ,
  (l = (((x :: l1)).reverse ++ xs))

noncomputable def reverse_alter_style2_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (w_inv : Int) (v_inv : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v_inv = (0 : Int))) ,
  (sll w_inv l1)
  ** (sll v_inv l2)
|--
  (sll w_inv (l).reverse)
) ∨
(
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v_inv : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v_inv = (0 : Int))) ,
  (sll v_inv l2)
|--
  “ (l1 = (l).reverse) ”
  &&  emp
)

noncomputable def reverse_alter_style2_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v_inv : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v_inv = (0 : Int))) ,
  (sll v_inv l2)
|--
  “ (l1 = (l).reverse) ”

noncomputable def reverse_alter_style2_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v_inv : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v_inv = (0 : Int))) ,
  (sll v_inv l2)
|--
  TT && emp 

noncomputable def reverse_alter_style2_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (w_inv : Int) (v_inv : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v_inv ≠ (0 : Int))) ,
  (sll w_inv l1)
  ** (sll v_inv l2)
|--
  “ (v_inv ≠ (0 : Int)) ” &&
  “ (l = ((l1).reverse ++ l2)) ” &&
  “ (v_inv ≠ (0 : Int)) ”
  &&  (sll v_inv l2)
  ** (sll w_inv l1)

noncomputable def reverse_alter_style2_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (v_inv : Int) (l2 : (List Int)) ,
forall (PreH1 : (v_inv ≠ (0 : Int))) ,
  (sll v_inv l2)
|--
  EX x : Int, EX xs : (List Int), EX v_inv_next : Int,
  “ (l2 = (x :: xs)) ”
  &&  ((&(((v_inv) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((v_inv) # struct "list") ->ₛ "next")) # Ptr |-> (v_inv_next))
  ** (sll v_inv_next xs)

noncomputable def reverse_alter_style3_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) ,
  ((( &( "v" ) )) # Ptr |->_)
  ** ((( &( "w" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (sll p l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def reverse_alter_style3_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) ,
  (sll p l)
|--
  (sll (0 : Int) (@List.nil Int))
  ** (sll p l)

noncomputable def reverse_alter_style3_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) ,
  (sll (0 : Int) (@List.nil Int))
  ** (sll p l)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (p = p) ”
  &&  (sll (0 : Int) (@List.nil Int))
  ** (sll p l)

noncomputable def reverse_alter_style3_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (p : Int) (w : Int) (v : Int) ,
forall (PreH1 : (w = (0 : Int))) (PreH2 : (v = p)) ,
  (sll w (@List.nil Int))
  ** (sll v l)
|--
  EX l1 : (List Int), EX l2 : (List Int),
  “ (l = ((l1).reverse ++ l2)) ”
  &&  (sll w l1)
  ** (sll v l2)
) ∨
(
forall (l : (List Int)) (p : Int) (w : Int) (v : Int) ,
forall (PreH1 : (w = (0 : Int))) (PreH2 : (w = (0 : Int))) (PreH3 : (v = p)) ,
  TT && emp 
|--
  “ (l = (((@List.nil Int)).reverse ++ l)) ”
  &&  emp
)

noncomputable def reverse_alter_style3_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (p : Int) (w : Int) (v : Int) ,
forall (PreH1 : (w = (0 : Int))) (PreH2 : (w = (0 : Int))) (PreH3 : (v = p)) ,
  (l = (((@List.nil Int)).reverse ++ l))

noncomputable def reverse_alter_style3_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (w : Int) (v : Int) (l2_new : (List Int)) (v_data : Int) (v_next : Int) ,
forall (PreH1 : (l2 = (v_data :: l2_new))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v ≠ (0 : Int))) ,
  ((&(((v) # struct "list") ->ₛ "data")) # Int |-> (v_data))
  ** ((&(((v) # struct "list") ->ₛ "next")) # Ptr |-> (w))
  ** (sll v_next l2_new)
  ** (sll w l1)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int),
  “ (l = ((l1_2).reverse ++ l2_2)) ”
  &&  (sll v l1_2)
  ** (sll v_next l2_2)
) ∨
(
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) (l2_new : (List Int)) (v_data : Int) ,
forall (PreH1 : (l2 = (v_data :: l2_new))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (l = (((v_data :: l1)).reverse ++ l2_new)) ”
  &&  emp
)

noncomputable def reverse_alter_style3_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) (l2_new : (List Int)) (v_data : Int) ,
forall (PreH1 : (l2 = (v_data :: l2_new))) (PreH2 : (l = ((l1).reverse ++ l2))) (PreH3 : (v ≠ (0 : Int))) ,
  (l = (((v_data :: l1)).reverse ++ l2_new))

noncomputable def reverse_alter_style3_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (w : Int) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  (sll w l1)
  ** (sll v l2)
|--
  (sll w (l).reverse)
) ∨
(
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  (sll v l2)
|--
  “ (l1 = (l).reverse) ”
  &&  emp
)

noncomputable def reverse_alter_style3_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  (sll v l2)
|--
  “ (l1 = (l).reverse) ”

noncomputable def reverse_alter_style3_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  (sll v l2)
|--
  TT && emp 

noncomputable def reverse_alter_style3_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (w : Int) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v ≠ (0 : Int))) ,
  (sll w l1)
  ** (sll v l2)
|--
  “ (v ≠ (0 : Int)) ” &&
  “ (l = ((l1).reverse ++ l2)) ” &&
  “ (v ≠ (0 : Int)) ”
  &&  (sll v l2)
  ** (sll w l1)

noncomputable def reverse_alter_style3_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l2 : (List Int)) (v : Int) ,
forall (PreH1 : (v ≠ (0 : Int))) ,
  (sll v l2)
|--
  EX l2_new : (List Int), EX v_data : Int, EX v_next : Int,
  “ (l2 = (v_data :: l2_new)) ”
  &&  ((&(((v) # struct "list") ->ₛ "data")) # Int |-> (v_data))
  ** ((&(((v) # struct "list") ->ₛ "next")) # Ptr |-> (v_next))
  ** (sll v_next l2_new)

noncomputable def append_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) ,
  ((( &( "u" ) )) # Ptr |->_)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (sll x l1)
  ** (sll y l2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def append_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (l1n : (List Int)) (x_data : Int) (l1a : (List Int)) (l1b : (List Int)) (t : Int) (t_data : Int) (t_next : Int) (u : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : ((l1a ++ (t_data :: l1b)) = l1)) (PreH2 : (t ≠ (0 : Int))) (PreH3 : (t_next = u)) (PreH4 : (l1 = (x_data :: l1n))) (PreH5 : (x ≠ (0 : Int))) ,
  ((( &( "t" ) )) # Ptr |-> (t))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (t_data))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** (sllseg x_2 t l1a)
  ** (sll u l1b)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (sll y l2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def append_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) (l1n : (List Int)) (x_data : Int) (x_next : Int) ,
forall (PreH1 : (l1 = (x_data :: l1n))) (PreH2 : (x ≠ (0 : Int))) ,
  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (x_next))
  ** (sll x_next l1n)
  ** (sll y l2)
|--
  EX l1a : (List Int), EX l1b : (List Int), EX t_data : Int, EX t_next : Int,
  “ ((l1a ++ (t_data :: l1b)) = l1) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (t_next = x_next) ” &&
  “ (l1 = (x_data :: l1n)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (t_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (sllseg x x l1a)
  ** (sll x_next l1b)
  ** (sll y l2)
) ∨
(
forall (l1 : (List Int)) (x : Int) (l1n : (List Int)) (x_data : Int) ,
forall (PreH1 : (l1 = (x_data :: l1n))) (PreH2 : (x ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (((@List.nil Int) ++ l1) = l1) ”
  &&  emp
)

noncomputable def append_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (x : Int) (l1n : (List Int)) (x_data : Int) ,
forall (PreH1 : (l1 = (x_data :: l1n))) (PreH2 : (x ≠ (0 : Int))) ,
  (((@List.nil Int) ++ l1) = l1)

noncomputable def append_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (l1n : (List Int)) (x_data : Int) (l1a : (List Int)) (l1b : (List Int)) (t : Int) (t_data : Int) (t_next : Int) (u : Int) (x_2 : Int) (y : Int) (l1b_new : (List Int)) (u_data : Int) (u_next : Int) ,
forall (PreH1 : (l1b = (u_data :: l1b_new))) (PreH2 : (u ≠ (0 : Int))) (PreH3 : ((l1a ++ (t_data :: l1b)) = l1)) (PreH4 : (t ≠ (0 : Int))) (PreH5 : (t_next = u)) (PreH6 : (l1 = (x_data :: l1n))) (PreH7 : (x ≠ (0 : Int))) ,
  ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (u_data))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (u_next))
  ** (sll u_next l1b_new)
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (t_data))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (sllseg x_2 t l1a)
  ** (sll y l2)
|--
  EX l1a_2 : (List Int), EX l1b_2 : (List Int), EX t_data_2 : Int, EX t_next_2 : Int,
  “ ((l1a_2 ++ (t_data_2 :: l1b_2)) = l1) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (t_next_2 = u_next) ” &&
  “ (l1 = (x_data :: l1n)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (t_data_2))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (t_next_2))
  ** (sllseg x_2 u l1a_2)
  ** (sll u_next l1b_2)
  ** (sll y l2)
) ∨
(
forall (l1 : (List Int)) (x : Int) (l1n : (List Int)) (x_data : Int) (l1a : (List Int)) (l1b : (List Int)) (t : Int) (t_data : Int) (t_next : Int) (u : Int) (x_2 : Int) (l1b_new : (List Int)) (u_data : Int) ,
forall (PreH1 : (t_data <= INT_MAX)) (PreH2 : (t_data >= INT_MIN)) (PreH3 : (l1b = (u_data :: l1b_new))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : ((l1a ++ (t_data :: l1b)) = l1)) (PreH6 : (t ≠ (0 : Int))) (PreH7 : (t_next = u)) (PreH8 : (l1 = (x_data :: l1n))) (PreH9 : (x ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (t_data))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (sllseg x_2 t l1a)
|--
  EX l1a_2 : (List Int),
  “ ((l1a_2 ++ (u_data :: l1b_new)) = l1) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (l1 = (x_data :: l1n)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  (sllseg x_2 u l1a_2)
)

noncomputable def append_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (l1n : (List Int)) (x_data : Int) (l1a : (List Int)) (l1b : (List Int)) (t : Int) (t_data : Int) (t_next : Int) (u : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (u = (0 : Int))) (PreH2 : ((l1a ++ (t_data :: l1b)) = l1)) (PreH3 : (t ≠ (0 : Int))) (PreH4 : (t_next = u)) (PreH5 : (l1 = (x_data :: l1n))) (PreH6 : (x ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (t_data))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (sllseg x_2 t l1a)
  ** (sll u l1b)
  ** (sll y l2)
|--
  (sll x_2 (l1 ++ l2))
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (l1n : (List Int)) (x_data : Int) (l1a : (List Int)) (l1b : (List Int)) (t : Int) (t_data : Int) (t_next : Int) (u : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (t_data <= INT_MAX)) (PreH2 : (t_data >= INT_MIN)) (PreH3 : (u = (0 : Int))) (PreH4 : ((l1a ++ (t_data :: l1b)) = l1)) (PreH5 : (t ≠ (0 : Int))) (PreH6 : (t_next = u)) (PreH7 : (l1 = (x_data :: l1n))) (PreH8 : (x ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (t_data))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (sllseg x_2 t l1a)
  ** (sll u l1b)
  ** (sll y l2)
|--
  (sll x_2 (l1 ++ l2))
)

noncomputable def append_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (l1n : (List Int)) (x_data : Int) (l1a : (List Int)) (l1b : (List Int)) (t : Int) (t_data : Int) (t_next : Int) (u : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (t_data <= INT_MAX)) (PreH2 : (t_data >= INT_MIN)) (PreH3 : (u = (0 : Int))) (PreH4 : ((l1a ++ (t_data :: l1b)) = l1)) (PreH5 : (t ≠ (0 : Int))) (PreH6 : (t_next = u)) (PreH7 : (l1 = (x_data :: l1n))) (PreH8 : (x ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (t_data))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (sllseg x_2 t l1a)
  ** (sll u l1b)
  ** (sll y l2)
|--
  (sll x_2 (l1 ++ l2))

noncomputable def append_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (sll x l1)
  ** (sll y l2)
|--
  (sll y (l1 ++ l2))
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (sll x l1)
|--
  “ (l2 = (l1 ++ l2)) ”
  &&  emp
)

noncomputable def append_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (sll x l1)
|--
  “ (l2 = (l1 ++ l2)) ”

noncomputable def append_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (sll x l1)
|--
  TT && emp 

noncomputable def append_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (sll x l1)
  ** (sll y l2)
|--
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  (sll x l1)
  ** (sll y l2)

noncomputable def append_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (l1n : (List Int)) (x_data : Int) (l1a : (List Int)) (l1b : (List Int)) (t : Int) (t_data : Int) (t_next : Int) (u : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (u ≠ (0 : Int))) (PreH2 : ((l1a ++ (t_data :: l1b)) = l1)) (PreH3 : (t ≠ (0 : Int))) (PreH4 : (t_next = u)) (PreH5 : (l1 = (x_data :: l1n))) (PreH6 : (x ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (t_data))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (sllseg x_2 t l1a)
  ** (sll u l1b)
  ** (sll y l2)
|--
  “ (u ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ ((l1a ++ (t_data :: l1b)) = l1) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (t_next = u) ” &&
  “ (l1 = (x_data :: l1n)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  (sll u l1b)
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (t_data))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (sllseg x_2 t l1a)
  ** (sll y l2)

noncomputable def append_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (sll x l1)
|--
  EX l1n : (List Int), EX x_data : Int, EX x_next : Int,
  “ (l1 = (x_data :: l1n)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (x_next))
  ** (sll x_next l1n)

noncomputable def append_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1b : (List Int)) (u : Int) ,
forall (PreH1 : (u ≠ (0 : Int))) ,
  (sll u l1b)
|--
  EX l1b_new : (List Int), EX u_data : Int, EX u_next : Int,
  “ (l1b = (u_data :: l1b_new)) ”
  &&  ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (u_data))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (u_next))
  ** (sll u_next l1b_new)

noncomputable def append_long_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) ,
  ((( &( "u" ) )) # Ptr |->_)
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (sll x l1)
  ** (sll y l2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def append_long_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) (a : Int) (l1b : (List Int)) (xn : Int) ,
forall (PreH1 : (l1 = (a :: l1b))) (PreH2 : (x ≠ (0 : Int))) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (xn))
  ** (sll xn l1b)
  ** ((( &( "u" ) )) # Ptr |-> (xn))
  ** ((( &( "t" ) )) # Ptr |->_)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (sll y l2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def append_long_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (a : Int) (l1b : (List Int)) (xn : Int) (l1a : (List Int)) (b : Int) (l1c : (List Int)) (t : Int) (t_next : Int) (u : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : ((l1a ++ (b :: l1c)) = l1)) (PreH2 : (t_next = u)) (PreH3 : (t ≠ (0 : Int))) (PreH4 : (xn ≠ (0 : Int))) (PreH5 : (l1 = (a :: l1b))) (PreH6 : (x ≠ (0 : Int))) ,
  ((( &( "t" ) )) # Ptr |-> (t))
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (b))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** (sllseg x_2 t l1a)
  ** (sll u l1c)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (sll y l2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def append_long_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) (a : Int) (l1b : (List Int)) (xn : Int) ,
forall (PreH1 : (xn ≠ (0 : Int))) (PreH2 : (l1 = (a :: l1b))) (PreH3 : (x ≠ (0 : Int))) ,
  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (xn))
  ** (sll xn l1b)
  ** (sll y l2)
|--
  EX l1a : (List Int), EX b : Int, EX l1c : (List Int), EX t_next : Int,
  “ ((l1a ++ (b :: l1c)) = l1) ” &&
  “ (t_next = xn) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (xn ≠ (0 : Int)) ” &&
  “ (l1 = (a :: l1b)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (b))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (sllseg x x l1a)
  ** (sll xn l1c)
  ** (sll y l2)
) ∨
(
forall (l1 : (List Int)) (x : Int) (a : Int) (l1b : (List Int)) (xn : Int) ,
forall (PreH1 : (xn ≠ (0 : Int))) (PreH2 : (l1 = (a :: l1b))) (PreH3 : (x ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (((@List.nil Int) ++ l1) = l1) ”
  &&  emp
)

noncomputable def append_long_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (x : Int) (a : Int) (l1b : (List Int)) (xn : Int) ,
forall (PreH1 : (xn ≠ (0 : Int))) (PreH2 : (l1 = (a :: l1b))) (PreH3 : (x ≠ (0 : Int))) ,
  (((@List.nil Int) ++ l1) = l1)

noncomputable def append_long_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (a : Int) (l1b : (List Int)) (xn : Int) (l1a : (List Int)) (b : Int) (l1c : (List Int)) (t : Int) (t_next : Int) (u : Int) (x_2 : Int) (y : Int) (c : Int) (l1d : (List Int)) (un : Int) ,
forall (PreH1 : (l1c = (c :: l1d))) (PreH2 : (u ≠ (0 : Int))) (PreH3 : ((l1a ++ (b :: l1c)) = l1)) (PreH4 : (t_next = u)) (PreH5 : (t ≠ (0 : Int))) (PreH6 : (xn ≠ (0 : Int))) (PreH7 : (l1 = (a :: l1b))) (PreH8 : (x ≠ (0 : Int))) ,
  ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (c))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (un))
  ** (sll un l1d)
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (b))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (sllseg x_2 t l1a)
  ** (sll y l2)
|--
  EX l1a_2 : (List Int), EX b_2 : Int, EX l1c_2 : (List Int), EX t_next_2 : Int,
  “ ((l1a_2 ++ (b_2 :: l1c_2)) = l1) ” &&
  “ (t_next_2 = un) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (xn ≠ (0 : Int)) ” &&
  “ (l1 = (a :: l1b)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (b_2))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (t_next_2))
  ** (sllseg x_2 u l1a_2)
  ** (sll un l1c_2)
  ** (sll y l2)
) ∨
(
forall (l1 : (List Int)) (x : Int) (a : Int) (l1b : (List Int)) (xn : Int) (l1a : (List Int)) (b : Int) (l1c : (List Int)) (t : Int) (t_next : Int) (u : Int) (x_2 : Int) (c : Int) (l1d : (List Int)) ,
forall (PreH1 : (b <= INT_MAX)) (PreH2 : (b >= INT_MIN)) (PreH3 : (l1c = (c :: l1d))) (PreH4 : (u ≠ (0 : Int))) (PreH5 : ((l1a ++ (b :: l1c)) = l1)) (PreH6 : (t_next = u)) (PreH7 : (t ≠ (0 : Int))) (PreH8 : (xn ≠ (0 : Int))) (PreH9 : (l1 = (a :: l1b))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (b))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (sllseg x_2 t l1a)
|--
  EX l1a_2 : (List Int),
  “ ((l1a_2 ++ (c :: l1d)) = l1) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (xn ≠ (0 : Int)) ” &&
  “ (l1 = (a :: l1b)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  (sllseg x_2 u l1a_2)
)

noncomputable def append_long_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (a : Int) (l1b : (List Int)) (xn : Int) (l1a : (List Int)) (b : Int) (l1c : (List Int)) (t : Int) (t_next : Int) (u : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (u = (0 : Int))) (PreH2 : ((l1a ++ (b :: l1c)) = l1)) (PreH3 : (t_next = u)) (PreH4 : (t ≠ (0 : Int))) (PreH5 : (xn ≠ (0 : Int))) (PreH6 : (l1 = (a :: l1b))) (PreH7 : (x ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (b))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (sllseg x_2 t l1a)
  ** (sll u l1c)
  ** (sll y l2)
|--
  (sll x_2 (l1 ++ l2))
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (a : Int) (l1b : (List Int)) (xn : Int) (l1a : (List Int)) (b : Int) (l1c : (List Int)) (t : Int) (t_next : Int) (u : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (b <= INT_MAX)) (PreH2 : (b >= INT_MIN)) (PreH3 : (u = (0 : Int))) (PreH4 : ((l1a ++ (b :: l1c)) = l1)) (PreH5 : (t_next = u)) (PreH6 : (t ≠ (0 : Int))) (PreH7 : (xn ≠ (0 : Int))) (PreH8 : (l1 = (a :: l1b))) (PreH9 : (x ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (b))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (sllseg x_2 t l1a)
  ** (sll u l1c)
  ** (sll y l2)
|--
  (sll x_2 (l1 ++ l2))
)

noncomputable def append_long_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (a : Int) (l1b : (List Int)) (xn : Int) (l1a : (List Int)) (b : Int) (l1c : (List Int)) (t : Int) (t_next : Int) (u : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (b <= INT_MAX)) (PreH2 : (b >= INT_MIN)) (PreH3 : (u = (0 : Int))) (PreH4 : ((l1a ++ (b :: l1c)) = l1)) (PreH5 : (t_next = u)) (PreH6 : (t ≠ (0 : Int))) (PreH7 : (xn ≠ (0 : Int))) (PreH8 : (l1 = (a :: l1b))) (PreH9 : (x ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (b))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (sllseg x_2 t l1a)
  ** (sll u l1c)
  ** (sll y l2)
|--
  (sll x_2 (l1 ++ l2))

noncomputable def append_long_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) (a : Int) (l1b : (List Int)) (xn : Int) ,
forall (PreH1 : (xn = (0 : Int))) (PreH2 : (l1 = (a :: l1b))) (PreH3 : (x ≠ (0 : Int))) ,
  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (sll xn l1b)
  ** (sll y l2)
|--
  (sll x (l1 ++ l2))
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (a : Int) (l1b : (List Int)) (xn : Int) ,
forall (PreH1 : (xn = (0 : Int))) (PreH2 : (l1 = (a :: l1b))) (PreH3 : (x ≠ (0 : Int))) ,
  (sll xn l1b)
|--
  “ ((l1 ++ l2) = (a :: l2)) ”
  &&  emp
)

noncomputable def append_long_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (a : Int) (l1b : (List Int)) (xn : Int) ,
forall (PreH1 : (xn = (0 : Int))) (PreH2 : (l1 = (a :: l1b))) (PreH3 : (x ≠ (0 : Int))) ,
  (sll xn l1b)
|--
  “ ((l1 ++ l2) = (a :: l2)) ”

noncomputable def append_long_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (x : Int) (a : Int) (l1b : (List Int)) (xn : Int) ,
forall (PreH1 : (xn = (0 : Int))) (PreH2 : (l1 = (a :: l1b))) (PreH3 : (x ≠ (0 : Int))) ,
  (sll xn l1b)
|--
  TT && emp 

noncomputable def append_long_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (sll x l1)
  ** (sll y l2)
|--
  (sll y (l1 ++ l2))
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (sll x l1)
|--
  “ (l2 = (l1 ++ l2)) ”
  &&  emp
)

noncomputable def append_long_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (sll x l1)
|--
  “ (l2 = (l1 ++ l2)) ”

noncomputable def append_long_return_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  (sll x l1)
|--
  TT && emp 

noncomputable def append_long_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (sll x l1)
  ** (sll y l2)
|--
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  (sll x l1)
  ** (sll y l2)

noncomputable def append_long_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (a : Int) (l1b : (List Int)) (xn : Int) (l1a : (List Int)) (b : Int) (l1c : (List Int)) (t : Int) (t_next : Int) (u : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (u ≠ (0 : Int))) (PreH2 : ((l1a ++ (b :: l1c)) = l1)) (PreH3 : (t_next = u)) (PreH4 : (t ≠ (0 : Int))) (PreH5 : (xn ≠ (0 : Int))) (PreH6 : (l1 = (a :: l1b))) (PreH7 : (x ≠ (0 : Int))) ,
  ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (b))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (sllseg x_2 t l1a)
  ** (sll u l1c)
  ** (sll y l2)
|--
  “ (u ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ ((l1a ++ (b :: l1c)) = l1) ” &&
  “ (t_next = u) ” &&
  “ (t ≠ (0 : Int)) ” &&
  “ (xn ≠ (0 : Int)) ” &&
  “ (l1 = (a :: l1b)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  (sll u l1c)
  ** ((&(((t) # struct "list") ->ₛ "data")) # Int |-> (b))
  ** ((&(((t) # struct "list") ->ₛ "next")) # Ptr |-> (t_next))
  ** (sllseg x_2 t l1a)
  ** (sll y l2)

noncomputable def append_long_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (sll x l1)
|--
  EX a : Int, EX l1b : (List Int), EX xn : Int,
  “ (l1 = (a :: l1b)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (xn))
  ** (sll xn l1b)

noncomputable def append_long_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1cd : (List Int)) (u : Int) ,
forall (PreH1 : (u ≠ (0 : Int))) ,
  (sll u l1cd)
|--
  EX c : Int, EX l1d : (List Int), EX un : Int,
  “ (l1cd = (c :: l1d)) ”
  &&  ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (c))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (un))
  ** (sll un l1d)

noncomputable def append_2p_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (x : Int) (y : Int) ,
  (sll x l1)
  ** (sll y l2)
|--
  EX l1a : (List Int), EX l1b : (List Int),
  “ ((l1a ++ l1b) = l1) ”
  &&  (sllbseg ( &( "x" ) ) ( &( "x" ) ) l1a)
  ** (sll x l1b)
  ** (sll y l2)
) ∨
(
forall (l1 : (List Int)) ,
  TT && emp 
|--
  EX l1a : (List Int),
  “ ((l1a ++ l1) = l1) ”
  &&  (sllbseg ( &( "x" ) ) ( &( "x" ) ) l1a)
)

noncomputable def append_2p_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (l1a : (List Int)) (l1b : (List Int)) (pt : Int) (pt_v : Int) (y : Int) ,
forall (PreH1 : ((l1a ++ l1b) = l1)) (PreH2 : (pt_v ≠ (0 : Int))) ,
  (sllbseg ( &( "x" ) ) pt l1a)
  ** ((pt) # Ptr |-> (pt_v))
  ** (sll pt_v l1b)
  ** (sll y l2)
|--
  EX l1a_2 : (List Int), EX l1b_2 : (List Int), EX pt_v_2 : Int,
  “ ((l1a_2 ++ l1b_2) = l1) ”
  &&  (sllbseg ( &( "x" ) ) &(((pt_v) # struct "list") ->ₛ "next") l1a_2)
  ** ((&(((pt_v) # struct "list") ->ₛ "next")) # Ptr |-> (pt_v_2))
  ** (sll pt_v_2 l1b_2)
  ** (sll y l2)
) ∨
(
forall (l1 : (List Int)) (l1a : (List Int)) (l1b : (List Int)) (pt : Int) (pt_v : Int) (x : Int) (l0 : (List Int)) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (l1b = (x :: l0))) (PreH4 : ((l1a ++ l1b) = l1)) (PreH5 : (pt_v ≠ (0 : Int))) ,
  ((&(((pt_v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (sllbseg ( &( "x" ) ) pt l1a)
  ** ((pt) # Ptr |-> (pt_v))
|--
  EX l1a_2 : (List Int),
  “ ((l1a_2 ++ l0) = l1) ”
  &&  (sllbseg ( &( "x" ) ) &(((pt_v) # struct "list") ->ₛ "next") l1a_2)
)

noncomputable def append_2p_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (l1a : (List Int)) (l1b : (List Int)) (pt_v : Int) (y : Int) (pres_v : Int) ,
forall (PreH1 : ((l1a ++ l1b) = l1)) (PreH2 : (pt_v = (0 : Int))) ,
  (sllseg pres_v y l1a)
  ** (sll pt_v l1b)
  ** (sll y l2)
|--
  (sll pres_v (l1 ++ l2))
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (l1a : (List Int)) (l1b : (List Int)) (pt_v : Int) (y : Int) (pres_v : Int) ,
forall (PreH1 : ((l1a ++ l1b) = l1)) (PreH2 : (pt_v = (0 : Int))) ,
  (sllseg pres_v y l1a)
  ** (sll pt_v l1b)
  ** (sll y l2)
|--
  (sll pres_v (l1 ++ l2))
)

noncomputable def append_2p_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (l1a : (List Int)) (l1b : (List Int)) (pt_v : Int) (y : Int) (pres_v : Int) ,
forall (PreH1 : ((l1a ++ l1b) = l1)) (PreH2 : (pt_v = (0 : Int))) ,
  (sllseg pres_v y l1a)
  ** (sll pt_v l1b)
  ** (sll y l2)
|--
  (sll pres_v (l1 ++ l2))

noncomputable def append_2p_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (l1a : (List Int)) (l1b : (List Int)) (pt : Int) (pt_v : Int) (y : Int) ,
forall (PreH1 : ((l1a ++ l1b) = l1)) (PreH2 : (pt_v = (0 : Int))) ,
  (sllbseg ( &( "x" ) ) pt l1a)
  ** ((pt) # Ptr |-> (y))
  ** (sll pt_v l1b)
  ** (sll y l2)
|--
  “ (y = y) ” &&
  “ ((l1a ++ l1b) = l1) ” &&
  “ (pt_v = (0 : Int)) ”
  &&  ((pt) # Ptr |-> (y))
  ** (sllbseg ( &( "x" ) ) pt l1a)
  ** (sll pt_v l1b)
  ** (sll y l2)

noncomputable def append_2p_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1a : (List Int)) (pt : Int) (y : Int) (pres : Int) (pt_v : Int) ,
forall (PreH1 : (pt_v = y)) ,
  ((pt) # Ptr |-> (pt_v))
  ** (sllbseg pres pt l1a)
|--
  EX pres_v : Int,
  ((pres) # Ptr |-> (pres_v))
  ** (sllseg pres_v y l1a)
) ∨
(
forall (l1a : (List Int)) (pt : Int) (y : Int) (pres : Int) (pt_v : Int) ,
forall (PreH1 : (pt_v = y)) ,
  ((pt) # Ptr |-> (pt_v))
  ** (sllbseg pres pt l1a)
|--
  EX pres_v : Int,
  ((pres) # Ptr |-> (pres_v))
  ** (sllseg pres_v y l1a)
)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_length_safety_wit_1 : length_safety_wit_1 (programVariables := programVariables)
  proof_of_length_safety_wit_3 : length_safety_wit_3 (programVariables := programVariables)
  proof_of_length_partial_solve_wit_1 : length_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_length_which_implies_wit_1 : length_which_implies_wit_1 (programVariables := programVariables)
  proof_of_reverse_safety_wit_1 : reverse_safety_wit_1 (programVariables := programVariables)
  proof_of_reverse_partial_solve_wit_1 : reverse_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_reverse_which_implies_wit_1 : reverse_which_implies_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style1_safety_wit_1 : reverse_alter_style1_safety_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style1_partial_solve_wit_1 : reverse_alter_style1_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style1_which_implies_wit_1 : reverse_alter_style1_which_implies_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style2_safety_wit_1 : reverse_alter_style2_safety_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style2_partial_solve_wit_1 : reverse_alter_style2_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style2_which_implies_wit_1 : reverse_alter_style2_which_implies_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style3_safety_wit_1 : reverse_alter_style3_safety_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style3_entail_wit_1 : reverse_alter_style3_entail_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style3_entail_wit_2 : reverse_alter_style3_entail_wit_2 (programVariables := programVariables)
  proof_of_reverse_alter_style3_partial_solve_wit_1 : reverse_alter_style3_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style3_which_implies_wit_1 : reverse_alter_style3_which_implies_wit_1 (programVariables := programVariables)
  proof_of_append_safety_wit_1 : append_safety_wit_1 (programVariables := programVariables)
  proof_of_append_safety_wit_2 : append_safety_wit_2 (programVariables := programVariables)
  proof_of_append_partial_solve_wit_1 : append_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_append_partial_solve_wit_2 : append_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_append_which_implies_wit_1 : append_which_implies_wit_1 (programVariables := programVariables)
  proof_of_append_which_implies_wit_2 : append_which_implies_wit_2 (programVariables := programVariables)
  proof_of_append_long_safety_wit_1 : append_long_safety_wit_1 (programVariables := programVariables)
  proof_of_append_long_safety_wit_2 : append_long_safety_wit_2 (programVariables := programVariables)
  proof_of_append_long_safety_wit_3 : append_long_safety_wit_3 (programVariables := programVariables)
  proof_of_append_long_partial_solve_wit_1 : append_long_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_append_long_partial_solve_wit_2 : append_long_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_append_long_which_implies_wit_1 : append_long_which_implies_wit_1 (programVariables := programVariables)
  proof_of_append_long_which_implies_wit_2 : append_long_which_implies_wit_2 (programVariables := programVariables)
  proof_of_append_2p_partial_solve_wit_1 : append_2p_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_length_safety_wit_2 : length_safety_wit_2 (programVariables := programVariables)
  proof_of_length_entail_wit_1 : length_entail_wit_1 (programVariables := programVariables)
  proof_of_length_entail_wit_2 : length_entail_wit_2 (programVariables := programVariables)
  proof_of_length_return_wit_1 : length_return_wit_1 (programVariables := programVariables)
  proof_of_reverse_entail_wit_1 : reverse_entail_wit_1 (programVariables := programVariables)
  proof_of_reverse_entail_wit_2 : reverse_entail_wit_2 (programVariables := programVariables)
  proof_of_reverse_return_wit_1 : reverse_return_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style1_entail_wit_1 : reverse_alter_style1_entail_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style1_entail_wit_2 : reverse_alter_style1_entail_wit_2 (programVariables := programVariables)
  proof_of_reverse_alter_style1_return_wit_1 : reverse_alter_style1_return_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style2_entail_wit_1 : reverse_alter_style2_entail_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style2_entail_wit_2 : reverse_alter_style2_entail_wit_2 (programVariables := programVariables)
  proof_of_reverse_alter_style2_return_wit_1 : reverse_alter_style2_return_wit_1 (programVariables := programVariables)
  proof_of_reverse_alter_style3_entail_wit_3 : reverse_alter_style3_entail_wit_3 (programVariables := programVariables)
  proof_of_reverse_alter_style3_entail_wit_4 : reverse_alter_style3_entail_wit_4 (programVariables := programVariables)
  proof_of_reverse_alter_style3_return_wit_1 : reverse_alter_style3_return_wit_1 (programVariables := programVariables)
  proof_of_append_entail_wit_1 : append_entail_wit_1 (programVariables := programVariables)
  proof_of_append_entail_wit_2 : append_entail_wit_2 (programVariables := programVariables)
  proof_of_append_return_wit_1 : append_return_wit_1 (programVariables := programVariables)
  proof_of_append_return_wit_2 : append_return_wit_2 (programVariables := programVariables)
  proof_of_append_long_entail_wit_1 : append_long_entail_wit_1 (programVariables := programVariables)
  proof_of_append_long_entail_wit_2 : append_long_entail_wit_2 (programVariables := programVariables)
  proof_of_append_long_return_wit_1 : append_long_return_wit_1 (programVariables := programVariables)
  proof_of_append_long_return_wit_2 : append_long_return_wit_2 (programVariables := programVariables)
  proof_of_append_long_return_wit_3 : append_long_return_wit_3 (programVariables := programVariables)
  proof_of_append_2p_entail_wit_1 : append_2p_entail_wit_1 (programVariables := programVariables)
  proof_of_append_2p_entail_wit_2 : append_2p_entail_wit_2 (programVariables := programVariables)
  proof_of_append_2p_return_wit_1 : append_2p_return_wit_1 (programVariables := programVariables)
  proof_of_append_2p_which_implies_wit_1 : append_2p_which_implies_wit_1 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_human.sll_goal
