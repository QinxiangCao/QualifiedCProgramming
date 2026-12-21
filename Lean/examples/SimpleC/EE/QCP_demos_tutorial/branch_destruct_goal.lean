import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_tutorial.branch_destruct_c_program
import SimpleC.EE.QCP_demos_tutorial.branch_destruct_c_program_spec

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.branch_destruct_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_tutorial.branch_destruct_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_tutorial.branch_destruct_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance branch_destruct_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def example_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.branch_destruct_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (((False ∨ (True ∧ (x < y))) ∨ (True ∧ (x = y))) ∨ (True ∧ (x > y))) ”

noncomputable def example_safety_wit_2_Less [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.branch_destruct_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x < 50)) (PreH2 : (x < y)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ ((False ∨ (True ∧ (x < 25))) ∨ (True ∧ (x < 50))) ”

noncomputable def example_safety_wit_3_Less25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.branch_destruct_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x = y)) (PreH2 : (x < 50)) (PreH3 : (x < y)) (PreH4 : (x < 25)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ False ”

noncomputable def example_safety_wit_4_Less50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.branch_destruct_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x = y)) (PreH2 : (x < 50)) (PreH3 : (x < y)) (PreH4 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ False ”

noncomputable def example_safety_wit_5_Eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.branch_destruct_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x ≠ y)) (PreH2 : (x < 50)) (PreH3 : (x = y)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ False ”

noncomputable def example_safety_wit_6_Greater [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.branch_destruct_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x = y)) (PreH2 : (x < 50)) (PreH3 : (x > y)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ False ”

noncomputable def example_return_wit_1_Less25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.branch_destruct_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x ≠ y)) (PreH2 : (x < 50)) (PreH3 : (x < y)) (PreH4 : (x < 25)) ,
  TT && emp 
|--
  “ (x ≠ y) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  emp

noncomputable def example_return_wit_2_Less50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.branch_destruct_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x ≠ y)) (PreH2 : (x < 50)) (PreH3 : (x < y)) (PreH4 : (x < 50)) ,
  TT && emp 
|--
  “ (x ≠ y) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  emp

noncomputable def example_return_wit_3_Eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.branch_destruct_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x = y)) (PreH2 : (x < 50)) (PreH3 : (x = y)) ,
  TT && emp 
|--
  “ (x = y) ” &&
  “ (1 = 1) ”
  &&  emp

noncomputable def example_return_wit_4_Greater [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.branch_destruct_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x ≠ y)) (PreH2 : (x < 50)) (PreH3 : (x > y)) ,
  TT && emp 
|--
  “ (x ≠ y) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  emp


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_example_safety_wit_1 : example_safety_wit_1 (programVariables := programVariables)
  proof_of_example_safety_wit_2_Less : example_safety_wit_2_Less (programVariables := programVariables)
  proof_of_example_safety_wit_3_Less25 : example_safety_wit_3_Less25 (programVariables := programVariables)
  proof_of_example_safety_wit_4_Less50 : example_safety_wit_4_Less50 (programVariables := programVariables)
  proof_of_example_safety_wit_5_Eq : example_safety_wit_5_Eq (programVariables := programVariables)
  proof_of_example_safety_wit_6_Greater : example_safety_wit_6_Greater (programVariables := programVariables)
  proof_of_example_return_wit_1_Less25 : example_return_wit_1_Less25 (programVariables := programVariables)
  proof_of_example_return_wit_2_Less50 : example_return_wit_2_Less50 (programVariables := programVariables)
  proof_of_example_return_wit_3_Eq : example_return_wit_3_Eq (programVariables := programVariables)
  proof_of_example_return_wit_4_Greater : example_return_wit_4_Greater (programVariables := programVariables)

end SimpleC.EE.QCP_demos_tutorial.branch_destruct_goal
