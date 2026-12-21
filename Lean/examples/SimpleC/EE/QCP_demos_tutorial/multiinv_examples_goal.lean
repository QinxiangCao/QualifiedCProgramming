import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program
import SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program_spec

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance multiinv_examples_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (50 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 50) ”

noncomputable def example_safety_wit_2_neq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x_2 <= 50)) (PreH2 : (y = 50)) (PreH3 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x_2))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (100 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 100) ”

noncomputable def example_safety_wit_3_neq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x_2 >= 100)) (PreH2 : (x_2 <= 50)) (PreH3 : (y = 50)) (PreH4 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x_2))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ False ”

noncomputable def example_safety_wit_4_neq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x_2 >= INT_MIN)) (PreH2 : (y <= INT_MAX)) (PreH3 : (y >= INT_MIN)) (PreH4 : (x_2 < 100)) (PreH5 : (x_2 <= 50)) (PreH6 : (y = 50)) (PreH7 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x_2))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (50 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 50) ”

noncomputable def example_safety_wit_5_neq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x_2 < 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x_2))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ ((x_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x_2 + 1)) ”

noncomputable def example_safety_wit_6_neq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x_2 < 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x_2))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def example_safety_wit_7_neq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x_2 >= 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x_2))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ ((x_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x_2 + 1)) ”

noncomputable def example_safety_wit_8_neq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x_2 >= 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x_2))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def example_safety_wit_9_neq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x_2 >= 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> ((x_2 + 1)))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ ((y + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y + 1)) ”

noncomputable def example_safety_wit_10_neq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x_2 >= 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> ((x_2 + 1)))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def example_safety_wit_11_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) (x_3 : Int) (y_2 : Int) ,
forall (PreH1 : (x_3 >= 50)) (PreH2 : (x_3 < 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> ((x_3 + 1)))
  ** ((( &( "y" ) )) # Int |-> (y_2))
|--
  “ ((y_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y_2 + 1)) ”

noncomputable def example_safety_wit_12_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) (x_3 : Int) (y_2 : Int) ,
forall (PreH1 : (x_3 >= 50)) (PreH2 : (x_3 < 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> ((x_3 + 1)))
  ** ((( &( "y" ) )) # Int |-> (y_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def example_safety_wit_13_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) (x_3 : Int) (y_2 : Int) ,
forall (PreH1 : (x_3 >= 50)) (PreH2 : (x_3 < 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x_3))
  ** ((( &( "y" ) )) # Int |-> (y_2))
|--
  “ ((x_3 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x_3 + 1)) ”

noncomputable def example_safety_wit_14_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) (x_3 : Int) (y_2 : Int) ,
forall (PreH1 : (x_3 >= 50)) (PreH2 : (x_3 < 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x_3))
  ** ((( &( "y" ) )) # Int |-> (y_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def example_safety_wit_15_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) (x_3 : Int) (y_2 : Int) ,
forall (PreH1 : (x_3 > 50)) (PreH2 : (x_3 = y_2)) (PreH3 : (x_2 >= 50)) (PreH4 : (x_2 >= INT_MIN)) (PreH5 : (y <= INT_MAX)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x_2 < 100)) (PreH8 : (x_2 <= 50)) (PreH9 : (y = 50)) (PreH10 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x_3))
  ** ((( &( "y" ) )) # Int |-> (y_2))
|--
  “ (100 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 100) ”

noncomputable def example_safety_wit_16_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) (x_3 : Int) (y_2 : Int) ,
forall (PreH1 : (x_3 < 100)) (PreH2 : (x_3 > 50)) (PreH3 : (x_3 = y_2)) (PreH4 : (x_2 >= 50)) (PreH5 : (x_2 >= INT_MIN)) (PreH6 : (y <= INT_MAX)) (PreH7 : (y >= INT_MIN)) (PreH8 : (x_2 < 100)) (PreH9 : (x_2 <= 50)) (PreH10 : (y = 50)) (PreH11 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x_3))
  ** ((( &( "y" ) )) # Int |-> (y_2))
|--
  “ (50 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 50) ”

noncomputable def example_safety_wit_17_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) (x_3 : Int) (y_2 : Int) ,
forall (PreH1 : (x_3 < 50)) (PreH2 : (x_3 < 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x_3))
  ** ((( &( "y" ) )) # Int |-> (y_2))
|--
  “ False ”

noncomputable def example_safety_wit_18_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) (x_3 : Int) (y_2 : Int) ,
forall (PreH1 : (x_3 ≠ y_2)) (PreH2 : (x_3 >= 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x_3))
  ** ((( &( "y" ) )) # Int |-> (y_2))
|--
  “ False ”

noncomputable def example_entail_wit_1_neq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x < 50)) ,
  TT && emp 
|--
  “ (x <= 50) ” &&
  “ (50 = 50) ” &&
  “ (x < 50) ”
  &&  emp

noncomputable def example_entail_wit_2_neq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x_2 < 100)) (PreH2 : (x_2 <= 50)) (PreH3 : (y = 50)) (PreH4 : (x < 50)) ,
  ((( &( "x" ) )) # Int |-> (x_2))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (x_2 >= INT_MIN) ” &&
  “ (y <= INT_MAX) ” &&
  “ (y >= INT_MIN) ” &&
  “ (x_2 < 100) ” &&
  “ (x_2 <= 50) ” &&
  “ (y = 50) ” &&
  “ (x < 50) ”
  &&  ((( &( "x" ) )) # Int |-> (x_2))
  ** ((( &( "y" ) )) # Int |-> (y))

noncomputable def example_entail_wit_3_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) (x_3 : Int) (y_2 : Int) ,
forall (PreH1 : (x_3 >= 50)) (PreH2 : (x_3 < 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)) ,
  TT && emp 
|--
  “ ((x_3 + 1) > 50) ” &&
  “ ((x_3 + 1) = (y_2 + 1)) ” &&
  “ (x_2 >= 50) ” &&
  “ (x_2 >= INT_MIN) ” &&
  “ (y <= INT_MAX) ” &&
  “ (y >= INT_MIN) ” &&
  “ (x_2 < 100) ” &&
  “ (x_2 <= 50) ” &&
  “ (y = 50) ” &&
  “ (x < 50) ”
  &&  emp

noncomputable def example_entail_wit_4_neq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x_2 < 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)) ,
  TT && emp 
|--
  “ ((x_2 + 1) <= 50) ” &&
  “ (y = 50) ” &&
  “ (x < 50) ”
  &&  emp

noncomputable def example_entail_wit_5_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) ,
forall (PreH1 : (x_2 >= 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)) ,
  TT && emp 
|--
  “ ((x_2 + 1) > 50) ” &&
  “ ((x_2 + 1) = (y + 1)) ” &&
  “ (x_2 >= 50) ” &&
  “ (x_2 >= INT_MIN) ” &&
  “ (y <= INT_MAX) ” &&
  “ (y >= INT_MIN) ” &&
  “ (x_2 < 100) ” &&
  “ (x_2 <= 50) ” &&
  “ (y = 50) ” &&
  “ (x < 50) ”
  &&  emp

noncomputable def example_return_wit_1_eq [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) (y : Int) (x_3 : Int) (y_2 : Int) ,
forall (PreH1 : (x_3 = y_2)) (PreH2 : (x_3 >= 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)) ,
  TT && emp 
|--
  “ (1 = 1) ”
  &&  emp

noncomputable def unmatched_safety_wit_1_skip [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x = 1)) ,
  ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def unmatched_safety_wit_2_skip [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : (x = 1)) ,
  ((( &( "x" ) )) # Int |-> (x))
|--
  “ False ”

noncomputable def unmatched_safety_wit_3_enter [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) ,
forall (PreH1 : (x_2 = (0 : Int))) (PreH2 : (x = (0 : Int))) ,
  ((( &( "x" ) )) # Int |-> (x_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def unmatched_safety_wit_4_enter [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) ,
forall (PreH1 : (x_2 ≠ (0 : Int))) (PreH2 : (x_2 = (0 : Int))) (PreH3 : (x = (0 : Int))) ,
  ((( &( "x" ) )) # Int |-> (x_2))
|--
  “ False ”

noncomputable def unmatched_safety_wit_5_enter [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) ,
forall (PreH1 : (x_2 = (0 : Int))) (PreH2 : (x_2 = (0 : Int))) (PreH3 : (x = (0 : Int))) ,
  ((( &( "x" ) )) # Int |-> (x_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def unmatched_safety_wit_6_skip [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : (x = 1)) ,
  ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def unmatched_entail_wit_1_enter [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x = (0 : Int))) ,
  TT && emp 
|--
  “ (x = (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  emp

noncomputable def unmatched_return_wit_1_skip [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : (x = 1)) ,
  TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (x = 1) ”
  &&  emp

noncomputable def unmatched_return_wit_2_enter [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (x_2 : Int) ,
forall (PreH1 : (x_2 = (0 : Int))) (PreH2 : (x_2 = (0 : Int))) (PreH3 : (x = (0 : Int))) ,
  TT && emp 
|--
  “ (1 = 1) ” &&
  “ (x = (0 : Int)) ”
  &&  emp


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_example_safety_wit_1 : example_safety_wit_1 (programVariables := programVariables)
  proof_of_example_safety_wit_2_neq : example_safety_wit_2_neq (programVariables := programVariables)
  proof_of_example_safety_wit_3_neq : example_safety_wit_3_neq (programVariables := programVariables)
  proof_of_example_safety_wit_4_neq : example_safety_wit_4_neq (programVariables := programVariables)
  proof_of_example_safety_wit_5_neq : example_safety_wit_5_neq (programVariables := programVariables)
  proof_of_example_safety_wit_6_neq : example_safety_wit_6_neq (programVariables := programVariables)
  proof_of_example_safety_wit_7_neq : example_safety_wit_7_neq (programVariables := programVariables)
  proof_of_example_safety_wit_8_neq : example_safety_wit_8_neq (programVariables := programVariables)
  proof_of_example_safety_wit_9_neq : example_safety_wit_9_neq (programVariables := programVariables)
  proof_of_example_safety_wit_10_neq : example_safety_wit_10_neq (programVariables := programVariables)
  proof_of_example_safety_wit_11_eq : example_safety_wit_11_eq (programVariables := programVariables)
  proof_of_example_safety_wit_12_eq : example_safety_wit_12_eq (programVariables := programVariables)
  proof_of_example_safety_wit_13_eq : example_safety_wit_13_eq (programVariables := programVariables)
  proof_of_example_safety_wit_14_eq : example_safety_wit_14_eq (programVariables := programVariables)
  proof_of_example_safety_wit_15_eq : example_safety_wit_15_eq (programVariables := programVariables)
  proof_of_example_safety_wit_16_eq : example_safety_wit_16_eq (programVariables := programVariables)
  proof_of_example_safety_wit_17_eq : example_safety_wit_17_eq (programVariables := programVariables)
  proof_of_example_safety_wit_18_eq : example_safety_wit_18_eq (programVariables := programVariables)
  proof_of_example_entail_wit_1_neq : example_entail_wit_1_neq (programVariables := programVariables)
  proof_of_example_entail_wit_2_neq : example_entail_wit_2_neq (programVariables := programVariables)
  proof_of_example_entail_wit_3_eq : example_entail_wit_3_eq (programVariables := programVariables)
  proof_of_example_entail_wit_4_neq : example_entail_wit_4_neq (programVariables := programVariables)
  proof_of_example_entail_wit_5_eq : example_entail_wit_5_eq (programVariables := programVariables)
  proof_of_example_return_wit_1_eq : example_return_wit_1_eq (programVariables := programVariables)
  proof_of_unmatched_safety_wit_1_skip : unmatched_safety_wit_1_skip (programVariables := programVariables)
  proof_of_unmatched_safety_wit_2_skip : unmatched_safety_wit_2_skip (programVariables := programVariables)
  proof_of_unmatched_safety_wit_3_enter : unmatched_safety_wit_3_enter (programVariables := programVariables)
  proof_of_unmatched_safety_wit_4_enter : unmatched_safety_wit_4_enter (programVariables := programVariables)
  proof_of_unmatched_safety_wit_5_enter : unmatched_safety_wit_5_enter (programVariables := programVariables)
  proof_of_unmatched_safety_wit_6_skip : unmatched_safety_wit_6_skip (programVariables := programVariables)
  proof_of_unmatched_entail_wit_1_enter : unmatched_entail_wit_1_enter (programVariables := programVariables)
  proof_of_unmatched_return_wit_1_skip : unmatched_return_wit_1_skip (programVariables := programVariables)
  proof_of_unmatched_return_wit_2_enter : unmatched_return_wit_2_enter (programVariables := programVariables)

end SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal
