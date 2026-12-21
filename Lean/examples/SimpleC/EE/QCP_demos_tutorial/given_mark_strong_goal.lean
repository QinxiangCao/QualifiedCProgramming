import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program
import SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program_spec

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.given_mark_strong_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance given_mark_strong_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def bounded_power_of_two_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  “ (32 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 32) ”

noncomputable def bounded_power_of_two_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
  TT && emp 
|--
  EX t : Int,
  “ ((0 : Int) < t) ” &&
  “ (t < 10) ” &&
  “ (32 = (Z.shiftl 1 (t + 2))) ”
  &&  emp
) ∨
(
  TT && emp 
|--
  EX t : Int,
  “ ((0 : Int) < t) ” &&
  “ (t < 10) ” &&
  “ (32 = (Z.shiftl 1 (t + 2))) ”
  &&  emp
)

noncomputable def given_of_marked_call_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (t : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) < t)) (PreH2 : (t < 10)) (PreH3 : (retval = (Z.shiftl 1 (t + 2)))) ,
  ((( &( "x" ) )) # Int |-> (retval))
|--
  “ ((Z.shiftl 1 (t + 2)) = (Z.shiftl 1 (t + 2))) ” &&
  “ ((0 : Int) < t) ” &&
  “ (t < 10) ” &&
  “ (retval = (Z.shiftl 1 (t + 2))) ”
  &&  ((( &( "x" ) )) # Int |-> ((Z.shiftl 1 (t + 2))))

noncomputable def given_of_marked_call_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (t : Int) (retval : Int) ,
forall (PreH1 : ((Z.shiftl 1 (t + 2)) = (Z.shiftl 1 (t + 2)))) (PreH2 : ((0 : Int) < t)) (PreH3 : (t < 10)) (PreH4 : (retval = (Z.shiftl 1 (t + 2)))) ,
  TT && emp 
|--
  EX u : Int,
  “ ((Z.shiftl 1 (t + 2)) = (Z.shiftl 1 u)) ” &&
  “ (u >= 2) ” &&
  “ ((0 : Int) < t) ” &&
  “ (t < 10) ” &&
  “ (retval = (Z.shiftl 1 (t + 2))) ”
  &&  emp

noncomputable def given_of_marked_call_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (t : Int) (retval : Int) (u : Int) ,
forall (PreH1 : ((Z.shiftl 1 (t + 2)) = (Z.shiftl 1 u))) (PreH2 : (u >= 2)) (PreH3 : ((0 : Int) < t)) (PreH4 : (t < 10)) (PreH5 : (retval = (Z.shiftl 1 (t + 2)))) ,
  TT && emp 
|--
  EX u_2 : Int,
  “ ((Z.shiftl 1 (t + 2)) = (Z.shiftl 1 u_2)) ” &&
  “ (u_2 >= 2) ”
  &&  emp

noncomputable def given_of_marked_call_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  TT && emp 

noncomputable def given_from_of_two_marked_calls_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (first_t : Int) (second_t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Z.shiftl 1 (second_t + 2)) = (Z.shiftl 1 (second_t + 2)))) (PreH2 : ((0 : Int) < second_t)) (PreH3 : (second_t < 10)) (PreH4 : (retval_2 = (Z.shiftl 1 (second_t + 2)))) (PreH5 : ((0 : Int) < first_t)) (PreH6 : (first_t < 10)) (PreH7 : (retval = (Z.shiftl 1 (first_t + 2)))) ,
  ((( &( "second" ) )) # Int |-> ((Z.shiftl 1 (second_t + 2))))
  ** ((( &( "first" ) )) # Int |-> ((Z.shiftl 1 (first_t + 2))))
|--
  “ (((Z.shiftl 1 (first_t + 2)) + (Z.shiftl 1 (second_t + 2))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.shiftl 1 (first_t + 2)) + (Z.shiftl 1 (second_t + 2)))) ”
) ∨
(
forall (first_t : Int) (second_t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Z.shiftl 1 (second_t + 2)) = (Z.shiftl 1 (second_t + 2)))) (PreH2 : ((0 : Int) < second_t)) (PreH3 : (second_t < 10)) (PreH4 : (retval_2 = (Z.shiftl 1 (second_t + 2)))) (PreH5 : ((0 : Int) < first_t)) (PreH6 : (first_t < 10)) (PreH7 : (retval = (Z.shiftl 1 (first_t + 2)))) ,
  ((( &( "second" ) )) # Int |-> ((Z.shiftl 1 (second_t + 2))))
  ** ((( &( "first" ) )) # Int |-> ((Z.shiftl 1 (first_t + 2))))
|--
  “ (((Z.shiftl 1 (first_t + 2)) + (Z.shiftl 1 (second_t + 2))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.shiftl 1 (first_t + 2)) + (Z.shiftl 1 (second_t + 2)))) ”
)

noncomputable def given_from_of_two_marked_calls_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (first_t : Int) (second_t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Z.shiftl 1 (second_t + 2)) = (Z.shiftl 1 (second_t + 2)))) (PreH2 : ((0 : Int) < second_t)) (PreH3 : (second_t < 10)) (PreH4 : (retval_2 = (Z.shiftl 1 (second_t + 2)))) (PreH5 : ((0 : Int) < first_t)) (PreH6 : (first_t < 10)) (PreH7 : (retval = (Z.shiftl 1 (first_t + 2)))) ,
  ((( &( "second" ) )) # Int |-> ((Z.shiftl 1 (second_t + 2))))
  ** ((( &( "first" ) )) # Int |-> ((Z.shiftl 1 (first_t + 2))))
|--
  “ (((Z.shiftl 1 (first_t + 2)) + (Z.shiftl 1 (second_t + 2))) <= INT_MAX) ”

noncomputable def given_from_of_two_marked_calls_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (first_t : Int) (second_t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Z.shiftl 1 (second_t + 2)) = (Z.shiftl 1 (second_t + 2)))) (PreH2 : ((0 : Int) < second_t)) (PreH3 : (second_t < 10)) (PreH4 : (retval_2 = (Z.shiftl 1 (second_t + 2)))) (PreH5 : ((0 : Int) < first_t)) (PreH6 : (first_t < 10)) (PreH7 : (retval = (Z.shiftl 1 (first_t + 2)))) ,
  ((( &( "second" ) )) # Int |-> ((Z.shiftl 1 (second_t + 2))))
  ** ((( &( "first" ) )) # Int |-> ((Z.shiftl 1 (first_t + 2))))
|--
  “ ((INT_MIN) <= ((Z.shiftl 1 (first_t + 2)) + (Z.shiftl 1 (second_t + 2)))) ”

noncomputable def given_from_of_two_marked_calls_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (first_t : Int) (second_t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) < second_t)) (PreH2 : (second_t < 10)) (PreH3 : (retval_2 = (Z.shiftl 1 (second_t + 2)))) (PreH4 : ((0 : Int) < first_t)) (PreH5 : (first_t < 10)) (PreH6 : (retval = (Z.shiftl 1 (first_t + 2)))) ,
  ((( &( "first" ) )) # Int |-> (retval))
|--
  “ ((Z.shiftl 1 (first_t + 2)) = (Z.shiftl 1 (first_t + 2))) ” &&
  “ ((0 : Int) < second_t) ” &&
  “ (second_t < 10) ” &&
  “ (retval_2 = (Z.shiftl 1 (second_t + 2))) ” &&
  “ ((0 : Int) < first_t) ” &&
  “ (first_t < 10) ” &&
  “ (retval = (Z.shiftl 1 (first_t + 2))) ”
  &&  ((( &( "first" ) )) # Int |-> ((Z.shiftl 1 (first_t + 2))))

noncomputable def given_from_of_two_marked_calls_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (first_t : Int) (second_t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Z.shiftl 1 (first_t + 2)) = (Z.shiftl 1 (first_t + 2)))) (PreH2 : ((0 : Int) < second_t)) (PreH3 : (second_t < 10)) (PreH4 : (retval_2 = (Z.shiftl 1 (second_t + 2)))) (PreH5 : ((0 : Int) < first_t)) (PreH6 : (first_t < 10)) (PreH7 : (retval = (Z.shiftl 1 (first_t + 2)))) ,
  ((( &( "second" ) )) # Int |-> (retval_2))
|--
  “ ((Z.shiftl 1 (second_t + 2)) = (Z.shiftl 1 (second_t + 2))) ” &&
  “ ((0 : Int) < second_t) ” &&
  “ (second_t < 10) ” &&
  “ (retval_2 = (Z.shiftl 1 (second_t + 2))) ” &&
  “ ((0 : Int) < first_t) ” &&
  “ (first_t < 10) ” &&
  “ (retval = (Z.shiftl 1 (first_t + 2))) ”
  &&  ((( &( "second" ) )) # Int |-> ((Z.shiftl 1 (second_t + 2))))

noncomputable def given_from_of_two_marked_calls_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (first_t : Int) (second_t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((Z.shiftl 1 (second_t + 2)) = (Z.shiftl 1 (second_t + 2)))) (PreH2 : ((0 : Int) < second_t)) (PreH3 : (second_t < 10)) (PreH4 : (retval_2 = (Z.shiftl 1 (second_t + 2)))) (PreH5 : ((0 : Int) < first_t)) (PreH6 : (first_t < 10)) (PreH7 : (retval = (Z.shiftl 1 (first_t + 2)))) ,
  TT && emp 
|--
  EX first_u : Int, EX second_u : Int,
  “ (first_u >= 2) ” &&
  “ (second_u >= 2) ” &&
  “ (((Z.shiftl 1 (first_t + 2)) + (Z.shiftl 1 (second_t + 2))) = ((Z.shiftl 1 first_u) + (Z.shiftl 1 second_u))) ”
  &&  emp

noncomputable def given_from_of_two_marked_calls_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  TT && emp 

noncomputable def given_from_of_two_marked_calls_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.given_mark_strong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (first_t : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) < first_t)) (PreH2 : (first_t < 10)) (PreH3 : (retval = (Z.shiftl 1 (first_t + 2)))) ,
  TT && emp 
|--
  “ ((0 : Int) < first_t) ” &&
  “ (first_t < 10) ” &&
  “ (retval = (Z.shiftl 1 (first_t + 2))) ”
  &&  emp


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_bounded_power_of_two_safety_wit_1 : bounded_power_of_two_safety_wit_1 (programVariables := programVariables)
  proof_of_given_of_marked_call_entail_wit_1 : given_of_marked_call_entail_wit_1 (programVariables := programVariables)
  proof_of_given_of_marked_call_entail_wit_2 : given_of_marked_call_entail_wit_2 (programVariables := programVariables)
  proof_of_given_of_marked_call_return_wit_1 : given_of_marked_call_return_wit_1 (programVariables := programVariables)
  proof_of_given_of_marked_call_partial_solve_wit_1 : given_of_marked_call_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_given_from_of_two_marked_calls_entail_wit_1 : given_from_of_two_marked_calls_entail_wit_1 (programVariables := programVariables)
  proof_of_given_from_of_two_marked_calls_entail_wit_2 : given_from_of_two_marked_calls_entail_wit_2 (programVariables := programVariables)
  proof_of_given_from_of_two_marked_calls_return_wit_1 : given_from_of_two_marked_calls_return_wit_1 (programVariables := programVariables)
  proof_of_given_from_of_two_marked_calls_partial_solve_wit_1 : given_from_of_two_marked_calls_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_given_from_of_two_marked_calls_partial_solve_wit_2 : given_from_of_two_marked_calls_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_bounded_power_of_two_return_wit_1 : bounded_power_of_two_return_wit_1 (programVariables := programVariables)
  proof_of_given_from_of_two_marked_calls_safety_wit_1 : given_from_of_two_marked_calls_safety_wit_1 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_tutorial.given_mark_strong_goal
