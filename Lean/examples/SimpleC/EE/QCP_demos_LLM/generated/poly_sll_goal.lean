import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.poly_sll_c_program
import SimpleC.EE.QCP_demos_LLM.generated.poly_sll_c_program_spec
import SimpleC.EE.QCP_demos_LLM.generated.poly_sll_def_h_program
import SimpleC.EE.QCP_demos_LLM.poly_sll_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.poly_sll_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.poly_sll_c_program
open SimpleC.EE.QCP_demos_LLM.generated.poly_sll_def_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.poly_sll_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance poly_sll_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def reverse_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A_2 : Type) (storeA : (Int -> ((A_2) -> Assertion))) (l : (List (A_2))) (p : Int) ,
  ((( &( "w" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA p l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def reverse_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A_2 : Type) (storeA : (Int -> ((A_2) -> Assertion))) (l : (List (A_2))) (p : Int) ,
  ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA p l)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (p = p) ”
  &&  ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA (0 : Int) (@List.nil (A_2)))
  ** ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA p l)

noncomputable def reverse_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A_2 : Type) (storeA : (Int -> ((A_2) -> Assertion))) (l : (List (A_2))) (p : Int) (w : Int) (v : Int) ,
forall (PreH1 : (w = (0 : Int))) (PreH2 : (v = p)) ,
  ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA w (@List.nil (A_2)))
  ** ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA v l)
|--
  EX l1 : (List (A_2)), EX l2 : (List (A_2)),
  “ (l = ((l1).reverse ++ l2)) ”
  &&  ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA w l1)
  ** ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA v l2)
) ∨
(
forall (A_2 : Type) (l : (List (A_2))) (p : Int) (w : Int) (v : Int) ,
forall (PreH1 : (w = (0 : Int))) (PreH2 : (v = p)) ,
  TT && emp 
|--
  “ (l = (((@List.nil (A_2))).reverse ++ l)) ”
  &&  emp
)

noncomputable def reverse_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A_2 : Type) (l : (List (A_2))) (p : Int) (w : Int) (v : Int) ,
forall (PreH1 : (w = (0 : Int))) (PreH2 : (v = p)) ,
  (l = (((@List.nil (A_2))).reverse ++ l))

noncomputable def reverse_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A_2 : Type) (storeA : (Int -> ((A_2) -> Assertion))) (l : (List (A_2))) (l1 : (List (A_2))) (l2 : (List (A_2))) (w : Int) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v ≠ (0 : Int))) ,
  ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA w l1)
  ** ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA v l2)
|--
  EX l1_2 : (List (A_2)), EX l2_2 : (List (A_2)), EX x : (A_2), EX xs : (List (A_2)), EX vnext : Int, EX vdata : Int,
  “ (l = ((l1_2).reverse ++ l2_2)) ” &&
  “ (v ≠ (0 : Int)) ” &&
  “ (l2_2 = (x :: xs)) ”
  &&  ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA w l1_2)
  ** ((&(((v) # struct "list") ->ₛ "data")) # Ptr |-> (vdata))
  ** (storeA vdata x)
  ** ((&(((v) # struct "list") ->ₛ "next")) # Ptr |-> (vnext))
  ** ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA vnext xs)

noncomputable def reverse_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A_2 : Type) (storeA : (Int -> ((A_2) -> Assertion))) (l : (List (A_2))) (l1 : (List (A_2))) (l2 : (List (A_2))) (x : (A_2)) (xs : (List (A_2))) (vnext : Int) (vdata : Int) (v : Int) (w : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (l2 = (x :: xs))) ,
  ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA w l1)
  ** ((&(((v) # struct "list") ->ₛ "data")) # Ptr |-> (vdata))
  ** (storeA vdata x)
  ** ((&(((v) # struct "list") ->ₛ "next")) # Ptr |-> (w))
  ** ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA vnext xs)
|--
  EX l1_2 : (List (A_2)), EX l2_2 : (List (A_2)),
  “ (l = ((l1_2).reverse ++ l2_2)) ”
  &&  ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA v l1_2)
  ** ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA vnext l2_2)
) ∨
(
forall (A_2 : Type) (l : (List (A_2))) (l1 : (List (A_2))) (l2 : (List (A_2))) (x : (A_2)) (xs : (List (A_2))) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (l2 = (x :: xs))) ,
  TT && emp 
|--
  “ (l = (((x :: l1)).reverse ++ xs)) ”
  &&  emp
)

noncomputable def reverse_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A_2 : Type) (l : (List (A_2))) (l1 : (List (A_2))) (l2 : (List (A_2))) (x : (A_2)) (xs : (List (A_2))) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v ≠ (0 : Int))) (PreH3 : (l2 = (x :: xs))) ,
  (l = (((x :: l1)).reverse ++ xs))

noncomputable def reverse_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A_2 : Type) (storeA : (Int -> ((A_2) -> Assertion))) (l : (List (A_2))) (l1 : (List (A_2))) (l2 : (List (A_2))) (w : Int) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA w l1)
  ** ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA v l2)
|--
  ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA w (l).reverse)
) ∨
(
forall (A_2 : Type) (storeA : (Int -> ((A_2) -> Assertion))) (l : (List (A_2))) (l1 : (List (A_2))) (l2 : (List (A_2))) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA v l2)
|--
  “ (l1 = (l).reverse) ”
  &&  emp
)

noncomputable def reverse_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A_2 : Type) (storeA : (Int -> ((A_2) -> Assertion))) (l : (List (A_2))) (l1 : (List (A_2))) (l2 : (List (A_2))) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA v l2)
|--
  “ (l1 = (l).reverse) ”

noncomputable def reverse_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A_2 : Type) (storeA : (Int -> ((A_2) -> Assertion))) (l : (List (A_2))) (l1 : (List (A_2))) (l2 : (List (A_2))) (v : Int) ,
forall (PreH1 : (l = ((l1).reverse ++ l2))) (PreH2 : (v = (0 : Int))) ,
  ((( (fun (A : Type) => SimpleC.EE.QCP_demos_LLM.poly_sll_lib.sll (A := A)) ) (A_2)) storeA v l2)
|--
  TT && emp 


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_reverse_safety_wit_1 : reverse_safety_wit_1 (programVariables := programVariables)
  proof_of_reverse_entail_wit_1 : reverse_entail_wit_1 (programVariables := programVariables)
  proof_of_reverse_entail_wit_3 : reverse_entail_wit_3 (programVariables := programVariables)
  proof_of_reverse_entail_wit_2 : reverse_entail_wit_2 (programVariables := programVariables)
  proof_of_reverse_entail_wit_4 : reverse_entail_wit_4 (programVariables := programVariables)
  proof_of_reverse_return_wit_1 : reverse_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.poly_sll_goal
