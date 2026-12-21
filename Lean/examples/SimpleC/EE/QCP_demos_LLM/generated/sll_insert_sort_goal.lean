import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program
import SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program_spec
import SimpleC.EE.QCP_demos_LLM.generated.sll_def_h_program
import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.QCP_demos_LLM.sll_insert_sort_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program
open SimpleC.EE.QCP_demos_LLM.generated.sll_def_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance sll_insert_sort_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def insertion_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (p : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2 : Int) (p2_v : Int) ,
forall (PreH1 : (node ≠ (0 : Int))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (strict_upperbound a l1)) ,
  ((( &( "node" ) )) # Ptr |-> (node))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((( &( "p2" ) )) # Ptr |-> (p2))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (p2_v))
  ** (sll p2_v l2)
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insertion_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (a : Int) (p : Int) (node : Int) ,
forall (PreH1 : (node ≠ (0 : Int))) ,
  ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** (sll p l)
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |->_)
|--
  EX l1 : (List Int), EX l2 : (List Int),
  “ (node ≠ (0 : Int)) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ (strict_upperbound a l1) ”
  &&  ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) ( &( "res" ) ) l1)
  ** (sll p l2)
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |->_)
) ∨
(
forall (l : (List Int)) (a : Int) (node : Int) ,
forall (PreH1 : (node ≠ (0 : Int))) ,
  TT && emp 
|--
  EX l1 : (List Int),
  “ (node ≠ (0 : Int)) ” &&
  “ (l = (l1 ++ l)) ” &&
  “ (strict_upperbound a l1) ”
  &&  (sllbseg ( &( "res" ) ) ( &( "res" ) ) l1)
)

noncomputable def insertion_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2 : Int) (p2_v : Int) (x : Int) (l0 : (List Int)) (y : Int) ,
forall (PreH1 : (x < a)) (PreH2 : (l2 = (x :: l0))) (PreH3 : (p2_v ≠ (0 : Int))) (PreH4 : (node ≠ (0 : Int))) (PreH5 : (l = (l1 ++ l2))) (PreH6 : (strict_upperbound a l1)) ,
  ((&(((p2_v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (sll y l0)
  ** ((&(((p2_v) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (p2_v))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |->_)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX p2_v_2 : Int,
  “ (node ≠ (0 : Int)) ” &&
  “ (l = (l1_2 ++ l2_2)) ” &&
  “ (strict_upperbound a l1_2) ”
  &&  ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) &(((p2_v) # struct "list") ->ₛ "next") l1_2)
  ** ((&(((p2_v) # struct "list") ->ₛ "next")) # Ptr |-> (p2_v_2))
  ** (sll p2_v_2 l2_2)
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |->_)
) ∨
(
forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2 : Int) (p2_v : Int) (x : Int) (l0 : (List Int)) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : (x < a)) (PreH4 : (l2 = (x :: l0))) (PreH5 : (p2_v ≠ (0 : Int))) (PreH6 : (node ≠ (0 : Int))) (PreH7 : (l = (l1 ++ l2))) (PreH8 : (strict_upperbound a l1)) ,
  ((&(((p2_v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (p2_v))
|--
  EX l1_2 : (List Int),
  “ (node ≠ (0 : Int)) ” &&
  “ (l = (l1_2 ++ l0)) ” &&
  “ (strict_upperbound a l1_2) ”
  &&  (sllbseg ( &( "res" ) ) &(((p2_v) # struct "list") ->ₛ "next") l1_2)
)

noncomputable def insertion_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2 : Int) (p2_v : Int) ,
forall (PreH1 : (p2_v = (0 : Int))) (PreH2 : (node ≠ (0 : Int))) (PreH3 : (l = (l1 ++ l2))) (PreH4 : (strict_upperbound a l1)) ,
  ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (p2_v))
  ** (sll p2_v l2)
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |->_)
|--
  (EX l1_2 : (List Int),
  “ (node ≠ (0 : Int)) ” &&
  “ (l = (l1_2 ++ (@List.nil Int))) ” &&
  “ (strict_upperbound a l1_2) ”
  &&  ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1_2)
  ** ((p2) # Ptr |-> ((0 : Int)))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |->_))
  ||
  (EX l1_3 : (List Int), EX x : Int, EX l0 : (List Int), EX u : Int, EX unext : Int,
  “ (node ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (x >= a) ” &&
  “ (l = (l1_3 ++ (x :: l0))) ” &&
  “ (strict_upperbound a l1_3) ”
  &&  ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1_3)
  ** ((p2) # Ptr |-> (u))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (unext))
  ** (sll unext l0)
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |->_))

noncomputable def insertion_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2 : Int) (p2_v : Int) (x : Int) (l0 : (List Int)) (y : Int) ,
forall (PreH1 : (x >= a)) (PreH2 : (l2 = (x :: l0))) (PreH3 : (p2_v ≠ (0 : Int))) (PreH4 : (node ≠ (0 : Int))) (PreH5 : (l = (l1 ++ l2))) (PreH6 : (strict_upperbound a l1)) ,
  ((&(((p2_v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (sll y l0)
  ** ((&(((p2_v) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (p2_v))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |->_)
|--
  (EX l1_2 : (List Int),
  “ (node ≠ (0 : Int)) ” &&
  “ (l = (l1_2 ++ (@List.nil Int))) ” &&
  “ (strict_upperbound a l1_2) ”
  &&  ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1_2)
  ** ((p2) # Ptr |-> ((0 : Int)))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |->_))
  ||
  (EX l1_3 : (List Int), EX x_2 : Int, EX l0_2 : (List Int), EX u : Int, EX unext : Int,
  “ (node ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (x_2 >= a) ” &&
  “ (l = (l1_3 ++ (x_2 :: l0_2))) ” &&
  “ (strict_upperbound a l1_3) ”
  &&  ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1_3)
  ** ((p2) # Ptr |-> (u))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (unext))
  ** (sll unext l0_2)
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |->_))

noncomputable def insertion_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (p2 : Int) ,
forall (PreH1 : (node ≠ (0 : Int))) (PreH2 : (l = (l1 ++ (@List.nil Int)))) (PreH3 : (strict_upperbound a l1)) ,
  ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (node))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
|--
  (EX resv : Int, EX l1_2 : (List Int),
  “ (node ≠ (0 : Int)) ” &&
  “ (l = (l1_2 ++ (@List.nil Int))) ” &&
  “ (strict_upperbound a l1_2) ”
  &&  ((( &( "res" ) )) # Ptr |-> (resv))
  ** (sllseg resv node l1_2)
  ** ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int))))
  ||
  (EX resv_2 : Int, EX l1_3 : (List Int), EX x : Int, EX l0 : (List Int), EX u : Int, EX unext : Int,
  “ (node ≠ (0 : Int)) ” &&
  “ (u ≠ (0 : Int)) ” &&
  “ (x >= a) ” &&
  “ (l = (l1_3 ++ (x :: l0))) ” &&
  “ (strict_upperbound a l1_3) ”
  &&  ((( &( "res" ) )) # Ptr |-> (resv_2))
  ** (sllseg resv_2 node l1_3)
  ** ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (unext))
  ** (sll unext l0))

noncomputable def insertion_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (x : Int) (l0 : (List Int)) (u : Int) (unext : Int) (p2 : Int) ,
forall (PreH1 : (node ≠ (0 : Int))) (PreH2 : (u ≠ (0 : Int))) (PreH3 : (x >= a)) (PreH4 : (l = (l1 ++ (x :: l0)))) (PreH5 : (strict_upperbound a l1)) ,
  ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (node))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (unext))
  ** (sll unext l0)
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |-> (u))
|--
  (EX resv : Int, EX l1_2 : (List Int),
  “ (node ≠ (0 : Int)) ” &&
  “ (l = (l1_2 ++ (@List.nil Int))) ” &&
  “ (strict_upperbound a l1_2) ”
  &&  ((( &( "res" ) )) # Ptr |-> (resv))
  ** (sllseg resv node l1_2)
  ** ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int))))
  ||
  (EX resv_2 : Int, EX l1_3 : (List Int), EX x_2 : Int, EX l0_2 : (List Int), EX u_2 : Int, EX unext_2 : Int,
  “ (node ≠ (0 : Int)) ” &&
  “ (u_2 ≠ (0 : Int)) ” &&
  “ (x_2 >= a) ” &&
  “ (l = (l1_3 ++ (x_2 :: l0_2))) ” &&
  “ (strict_upperbound a l1_3) ”
  &&  ((( &( "res" ) )) # Ptr |-> (resv_2))
  ** (sllseg resv_2 node l1_3)
  ** ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |-> (u_2))
  ** ((&(((u_2) # struct "list") ->ₛ "data")) # Int |-> (x_2))
  ** ((&(((u_2) # struct "list") ->ₛ "next")) # Ptr |-> (unext_2))
  ** (sll unext_2 l0_2))

noncomputable def insertion_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (a : Int) (node : Int) (resv : Int) (l1 : (List Int)) ,
forall (PreH1 : (node ≠ (0 : Int))) (PreH2 : (l = (l1 ++ (@List.nil Int)))) (PreH3 : (strict_upperbound a l1)) ,
  (sllseg resv node l1)
  ** ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
|--
  EX l0 : (List Int),
  “ (l0 = (insert (a) (l))) ”
  &&  (sll resv l0)
) ∨
(
forall (l : (List Int)) (a : Int) (node : Int) (resv : Int) (l1 : (List Int)) ,
forall (PreH1 : (a <= INT_MAX)) (PreH2 : (a >= INT_MIN)) (PreH3 : (node ≠ (0 : Int))) (PreH4 : (l = (l1 ++ (@List.nil Int)))) (PreH5 : (strict_upperbound a l1)) ,
  (sllseg resv node l1)
  ** ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
|--
  (sll resv (insert (a) (l)))
)

noncomputable def insertion_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (node : Int) (resv : Int) (l1 : (List Int)) ,
forall (PreH1 : (a <= INT_MAX)) (PreH2 : (a >= INT_MIN)) (PreH3 : (node ≠ (0 : Int))) (PreH4 : (l = (l1 ++ (@List.nil Int)))) (PreH5 : (strict_upperbound a l1)) ,
  (sllseg resv node l1)
  ** ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
|--
  (sll resv (insert (a) (l)))

noncomputable def insertion_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (a : Int) (node : Int) (resv : Int) (l1 : (List Int)) (x : Int) (l0 : (List Int)) (u : Int) (unext : Int) ,
forall (PreH1 : (node ≠ (0 : Int))) (PreH2 : (u ≠ (0 : Int))) (PreH3 : (x >= a)) (PreH4 : (l = (l1 ++ (x :: l0)))) (PreH5 : (strict_upperbound a l1)) ,
  (sllseg resv node l1)
  ** ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (unext))
  ** (sll unext l0)
|--
  EX l0_2 : (List Int),
  “ (l0_2 = (insert (a) (l))) ”
  &&  (sll resv l0_2)
) ∨
(
forall (l : (List Int)) (a : Int) (node : Int) (resv : Int) (l1 : (List Int)) (x : Int) (l0 : (List Int)) (u : Int) (unext : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (a <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (a >= INT_MIN)) (PreH5 : (node ≠ (0 : Int))) (PreH6 : (u ≠ (0 : Int))) (PreH7 : (x >= a)) (PreH8 : (l = (l1 ++ (x :: l0)))) (PreH9 : (strict_upperbound a l1)) ,
  (sllseg resv node l1)
  ** ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (unext))
  ** (sll unext l0)
|--
  (sll resv (insert (a) (l)))
)

noncomputable def insertion_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (node : Int) (resv : Int) (l1 : (List Int)) (x : Int) (l0 : (List Int)) (u : Int) (unext : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (a <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (a >= INT_MIN)) (PreH5 : (node ≠ (0 : Int))) (PreH6 : (u ≠ (0 : Int))) (PreH7 : (x >= a)) (PreH8 : (l = (l1 ++ (x :: l0)))) (PreH9 : (strict_upperbound a l1)) ,
  (sllseg resv node l1)
  ** ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |-> (u))
  ** ((&(((u) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** ((&(((u) # struct "list") ->ₛ "next")) # Ptr |-> (unext))
  ** (sll unext l0)
|--
  (sll resv (insert (a) (l)))

noncomputable def insertion_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (node : Int) (l1 : (List Int)) (l2 : (List Int)) (p2 : Int) (p2_v : Int) ,
forall (PreH1 : (p2_v ≠ (0 : Int))) (PreH2 : (node ≠ (0 : Int))) (PreH3 : (l = (l1 ++ l2))) (PreH4 : (strict_upperbound a l1)) ,
  ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (p2_v))
  ** (sll p2_v l2)
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |->_)
|--
  EX x : Int, EX l0 : (List Int), EX y : Int,
  “ (l2 = (x :: l0)) ” &&
  “ (p2_v ≠ (0 : Int)) ” &&
  “ (node ≠ (0 : Int)) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ (strict_upperbound a l1) ”
  &&  ((&(((p2_v) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (sll y l0)
  ** ((&(((p2_v) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((node) # struct "list") ->ₛ "data")) # Int |-> (a))
  ** (sllbseg ( &( "res" ) ) p2 l1)
  ** ((p2) # Ptr |-> (p2_v))
  ** ((&(((node) # struct "list") ->ₛ "next")) # Ptr |->_)

noncomputable def insertion_sort_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (x : Int) ,
  ((( &( "res" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (sll x l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insertion_sort_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (x : Int) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (res : Int) (p : Int) ,
forall (PreH1 : (l = (l1 ++ l2))) (PreH2 : (Permutation l1 l0)) (PreH3 : (increasing l0)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "q" ) )) # Ptr |->_)
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** (sll res l0)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (sll p l2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def insertion_sort_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (x : Int) ,
  (sll x l)
|--
  EX l0 : (List Int), EX l1 : (List Int), EX l2 : (List Int),
  “ (l = (l1 ++ l2)) ” &&
  “ (Permutation l1 l0) ” &&
  “ (increasing l0) ”
  &&  (sll (0 : Int) l0)
  ** (sll x l2)
) ∨
(
forall (l : (List Int)) ,
  TT && emp 
|--
  EX l1 : (List Int),
  “ (l = (l1 ++ l)) ” &&
  “ (Permutation l1 (@List.nil Int)) ” &&
  “ (increasing (@List.nil Int)) ”
  &&  emp
)

noncomputable def insertion_sort_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (p : Int) (x : Int) (l0_2 : (List Int)) (y : Int) (retval : Int) (l0_3 : (List Int)) ,
forall (PreH1 : (l0_3 = (insert (x) (l0)))) (PreH2 : (l2 = (x :: l0_2))) (PreH3 : (p ≠ (0 : Int))) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (Permutation l1 l0)) (PreH6 : (increasing l0)) ,
  (sll retval l0_3)
  ** (sll y l0_2)
  ** ((( &( "q" ) )) # Ptr |-> (y))
|--
  EX l0_4 : (List Int), EX l1_2 : (List Int), EX l2_2 : (List Int),
  “ (l = (l1_2 ++ l2_2)) ” &&
  “ (Permutation l1_2 l0_4) ” &&
  “ (increasing l0_4) ”
  &&  ((( &( "q" ) )) # Ptr |->_)
  ** (sll retval l0_4)
  ** (sll y l2_2)
) ∨
(
forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (p : Int) (x : Int) (l0_2 : (List Int)) (l0_3 : (List Int)) ,
forall (PreH1 : (l0_3 = (insert (x) (l0)))) (PreH2 : (l2 = (x :: l0_2))) (PreH3 : (p ≠ (0 : Int))) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (Permutation l1 l0)) (PreH6 : (increasing l0)) ,
  TT && emp 
|--
  EX l1_2 : (List Int),
  “ ((l1 ++ l2) = (l1_2 ++ l0_2)) ” &&
  “ (Permutation l1_2 (insert (x) (l0))) ” &&
  “ (increasing (insert (x) (l0))) ”
  &&  emp
)

noncomputable def insertion_sort_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (res : Int) (p : Int) ,
forall (PreH1 : (p = (0 : Int))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (Permutation l1 l0)) (PreH4 : (increasing l0)) ,
  (sll res l0)
  ** (sll p l2)
|--
  EX l0_2 : (List Int),
  “ (Permutation l l0_2) ” &&
  “ (increasing l0_2) ”
  &&  (sll res l0_2)
) ∨
(
forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (p : Int) ,
forall (PreH1 : (p = (0 : Int))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (Permutation l1 l0)) (PreH4 : (increasing l0)) ,
  (sll p l2)
|--
  “ (Permutation l l0) ”
  &&  emp
)

noncomputable def insertion_sort_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (p : Int) ,
forall (PreH1 : (p = (0 : Int))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (Permutation l1 l0)) (PreH4 : (increasing l0)) ,
  (sll p l2)
|--
  “ (Permutation l l0) ”

noncomputable def insertion_sort_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (p : Int) ,
forall (PreH1 : (p = (0 : Int))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (Permutation l1 l0)) (PreH4 : (increasing l0)) ,
  (sll p l2)
|--
  TT && emp 

noncomputable def insertion_sort_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (res : Int) (p : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (Permutation l1 l0)) (PreH4 : (increasing l0)) ,
  (sll res l0)
  ** (sll p l2)
|--
  EX x : Int, EX l0_2 : (List Int), EX y : Int,
  “ (l2 = (x :: l0_2)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ (Permutation l1 l0) ” &&
  “ (increasing l0) ”
  &&  ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (sll y l0_2)
  ** ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (sll res l0)

noncomputable def insertion_sort_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l0 : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (res : Int) (p : Int) (x : Int) (l0_2 : (List Int)) (y : Int) ,
forall (PreH1 : (l2 = (x :: l0_2))) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (l = (l1 ++ l2))) (PreH4 : (Permutation l1 l0)) (PreH5 : (increasing l0)) ,
  ((&(((p) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** (sll y l0_2)
  ** ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (sll res l0)
|--
  “ (p ≠ (0 : Int)) ” &&
  “ (l2 = (x :: l0_2)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ (Permutation l1 l0) ” &&
  “ (increasing l0) ”
  &&  ((&(((p) # struct "list") ->ₛ "data")) # Int |-> (x))
  ** (sll res l0)
  ** ((&(((p) # struct "list") ->ₛ "next")) # Ptr |->_)
  ** (sll y l0_2)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_insertion_safety_wit_1 : insertion_safety_wit_1 (programVariables := programVariables)
  proof_of_insertion_entail_wit_3_2 : insertion_entail_wit_3_2 (programVariables := programVariables)
  proof_of_insertion_partial_solve_wit_1 : insertion_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_insertion_sort_safety_wit_1 : insertion_sort_safety_wit_1 (programVariables := programVariables)
  proof_of_insertion_sort_safety_wit_2 : insertion_sort_safety_wit_2 (programVariables := programVariables)
  proof_of_insertion_sort_partial_solve_wit_1 : insertion_sort_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_insertion_sort_partial_solve_wit_2 : insertion_sort_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_insertion_entail_wit_1 : insertion_entail_wit_1 (programVariables := programVariables)
  proof_of_insertion_entail_wit_2 : insertion_entail_wit_2 (programVariables := programVariables)
  proof_of_insertion_entail_wit_3_1 : insertion_entail_wit_3_1 (programVariables := programVariables)
  proof_of_insertion_entail_wit_4_1 : insertion_entail_wit_4_1 (programVariables := programVariables)
  proof_of_insertion_entail_wit_4_2 : insertion_entail_wit_4_2 (programVariables := programVariables)
  proof_of_insertion_return_wit_1 : insertion_return_wit_1 (programVariables := programVariables)
  proof_of_insertion_return_wit_2 : insertion_return_wit_2 (programVariables := programVariables)
  proof_of_insertion_sort_entail_wit_1 : insertion_sort_entail_wit_1 (programVariables := programVariables)
  proof_of_insertion_sort_entail_wit_2 : insertion_sort_entail_wit_2 (programVariables := programVariables)
  proof_of_insertion_sort_return_wit_1 : insertion_sort_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal
