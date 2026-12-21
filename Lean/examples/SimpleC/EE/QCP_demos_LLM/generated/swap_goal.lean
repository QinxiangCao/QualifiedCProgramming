import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.swap_c_program
import SimpleC.EE.QCP_demos_LLM.generated.swap_c_program_spec

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.swap_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.swap_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.swap_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance swap_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def swap_return_wit_1_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (px : Int) (py : Int) ,
forall (PreH1 : (px = py)) ,
  ((py) # Int |-> (x))
|--
  ((px) # Int |-> (x))

noncomputable def swap_return_wit_2_neq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (px : Int) (py : Int) ,
  ((px) # Int |-> (y))
  ** ((py) # Int |-> (x))
|--
  ((px) # Int |-> (y))
  ** ((py) # Int |-> (x))

noncomputable def swap_partial_solve_wit_1_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (px : Int) (py : Int) ,
forall (PreH1 : (px = py)) ,
  ((px) # Int |-> (x))
|--
  “ (px = py) ”
  &&  ((py) # Int |-> (x))

noncomputable def swap_partial_solve_wit_2_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (px : Int) (py : Int) ,
forall (PreH1 : (px = py)) ,
  ((py) # Int |-> (x))
|--
  “ (px = py) ”
  &&  ((px) # Int |->_)

noncomputable def swap_partial_solve_wit_3_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (px : Int) (py : Int) ,
forall (PreH1 : (px = py)) ,
  ((px) # Int |-> (x))
|--
  “ (px = py) ”
  &&  ((py) # Int |->_)

noncomputable def swap_test1_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (x ≠ y)) (PreH2 : (x_v = 1)) (PreH3 : (y_v = 2)) ,
  ((x) # Int |-> (y_v))
  ** ((y) # Int |-> (x_v))
|--
  EX y_v_2 : Int, EX x_v_2 : Int,
  “ (y_v_2 = 1) ” &&
  “ (x_v_2 = 2) ”
  &&  ((y) # Int |-> (y_v_2))
  ** ((x) # Int |-> (x_v_2))

noncomputable def swap_test1_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (x ≠ y)) (PreH2 : (x_v = 1)) (PreH3 : (y_v = 2)) ,
  ((x) # Int |-> (x_v))
  ** ((y) # Int |-> (y_v))
|--
  “ (x ≠ y) ” &&
  “ (x_v = 1) ” &&
  “ (y_v = 2) ”
  &&  ((x) # Int |-> (x_v))
  ** ((y) # Int |-> (y_v))

noncomputable def swap_test2_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (x_v : Int) ,
forall (PreH1 : (x = y)) (PreH2 : (x_v = 1)) ,
  ((x) # Int |-> (x_v))
|--
  EX y_v : Int,
  “ (y_v = 1) ”
  &&  ((y) # Int |-> (y_v))

noncomputable def swap_test2_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.swap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (x_v : Int) ,
forall (PreH1 : (x = y)) (PreH2 : (x_v = 1)) ,
  ((x) # Int |-> (x_v))
|--
  “ (x = y) ” &&
  “ (x = y) ” &&
  “ (x_v = 1) ”
  &&  ((x) # Int |-> (x_v))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_swap_return_wit_1_eq : swap_return_wit_1_eq (programVariables := programVariables)
  proof_of_swap_return_wit_2_neq : swap_return_wit_2_neq (programVariables := programVariables)
  proof_of_swap_partial_solve_wit_1_eq : swap_partial_solve_wit_1_eq (programVariables := programVariables)
  proof_of_swap_partial_solve_wit_2_eq : swap_partial_solve_wit_2_eq (programVariables := programVariables)
  proof_of_swap_partial_solve_wit_3_eq : swap_partial_solve_wit_3_eq (programVariables := programVariables)
  proof_of_swap_test1_return_wit_1 : swap_test1_return_wit_1 (programVariables := programVariables)
  proof_of_swap_test1_partial_solve_wit_1 : swap_test1_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_swap_test2_return_wit_1 : swap_test2_return_wit_1 (programVariables := programVariables)
  proof_of_swap_test2_partial_solve_wit_1 : swap_test2_partial_solve_wit_1 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.swap_goal
