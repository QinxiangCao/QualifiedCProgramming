import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_tutorial.swap_simple5_c_program
import SimpleC.EE.QCP_demos_tutorial.swap_simple5_c_program_spec
import SimpleC.EE.QCP_demos_tutorial.swap_simple5_h_program
import SimpleC.EE.QCP_demos_tutorial.int_pair_additional_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.swap_simple5_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_tutorial.swap_simple5_c_program
open SimpleC.EE.QCP_demos_tutorial.swap_simple5_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_tutorial.swap_simple5_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance swap_simple5_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def swap_int_pair_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.swap_simple5_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** (store_int_pair p x y)
|--
  ((&(((p) # struct "int_pair") ->ₛ "b")) # Int |-> (y))
  ** ((&(((p) # struct "int_pair") ->ₛ "a")) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (p))

noncomputable def swap_int_pair_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.swap_simple5_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
  ((( &( "temp" ) )) # Int |-> (x))
  ** ((&(((p) # struct "int_pair") ->ₛ "b")) # Int |-> (x))
  ** ((&(((p) # struct "int_pair") ->ₛ "a")) # Int |-> (y))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  (store_int_pair p y x)
  ** ((( &( "temp" ) )) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (p))

noncomputable def swap_int_pair_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.swap_simple5_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
  (store_int_pair p y x)
|--
  (store_int_pair p y x)

noncomputable def swap_int_pair2_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.swap_simple5_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
  (store_int_pair p y x)
|--
  (store_int_pair p y x)

noncomputable def swap_int_pair2_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.swap_simple5_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
  (store_int_pair p x y)
|--
  ((&(((p) # struct "int_pair") ->ₛ "a")) # Int |-> (x))
  ** (store_int_pair_y_only p y)

noncomputable def swap_int_pair2_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.swap_simple5_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
  (store_int_pair p x y)
|--
  ((&(((p) # struct "int_pair") ->ₛ "b")) # Int |-> (y))
  ** (store_int_pair_x_only p x)

noncomputable def swap_int_pair2_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.swap_simple5_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
  (store_int_pair p x y)
|--
  ((&(((p) # struct "int_pair") ->ₛ "a")) # Int |->_)
  ** (store_int_pair_y_only p y)

noncomputable def swap_int_pair2_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.swap_simple5_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (y : Int) (p : Int) ,
  (store_int_pair p y y)
|--
  ((&(((p) # struct "int_pair") ->ₛ "b")) # Int |->_)
  ** (store_int_pair_x_only p y)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_swap_int_pair_entail_wit_1 : swap_int_pair_entail_wit_1 (programVariables := programVariables)
  proof_of_swap_int_pair_entail_wit_2 : swap_int_pair_entail_wit_2 (programVariables := programVariables)
  proof_of_swap_int_pair_return_wit_1 : swap_int_pair_return_wit_1 (programVariables := programVariables)
  proof_of_swap_int_pair2_return_wit_1 : swap_int_pair2_return_wit_1 (programVariables := programVariables)
  proof_of_swap_int_pair2_partial_solve_wit_1 : swap_int_pair2_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_swap_int_pair2_partial_solve_wit_2 : swap_int_pair2_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_swap_int_pair2_partial_solve_wit_3 : swap_int_pair2_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_swap_int_pair2_partial_solve_wit_4 : swap_int_pair2_partial_solve_wit_4 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_tutorial.swap_simple5_goal
