import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program
import SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program_spec
import SimpleC.EE.QCP_demos_LLM.simple_arith.PDiv_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program
open SimpleC.EE.QCP_demos_LLM
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance div_test_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def div_test_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (INT_MIN < a)) (PreH2 : (a <= INT_MAX)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : (INT_MIN < c)) (PreH6 : (c <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def div_test_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (c = (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def div_test_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ (((a * b) ≠ (-9223372036854775808)) ∨ (c ≠ (-1))) ” &&
  “ (c ≠ (0 : Int)) ”

noncomputable def div_test_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((a * b) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (a * b)) ”

noncomputable def div_test_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (c ≠ (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int64 |-> ((Z.quot (a * b) c)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def div_test_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((Z.quot (a * b) c) < (0 : Int))) (PreH2 : (c ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int64 |-> ((Z.quot (a * b) c)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def div_test_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((Z.quot (a * b) c) >= (0 : Int))) (PreH2 : (c ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((Z.quot (a * b) c) = (Pos_Div ((a * b)) (c) ((0 : Int)))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((Z.quot (a * b) c) >= (0 : Int))) (PreH2 : (c ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((Z.quot (a * b) c) = (Pos_Div ((a * b)) (c) ((0 : Int)))) ”
  &&  emp
)

noncomputable def div_test_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((Z.quot (a * b) c) >= (0 : Int))) (PreH2 : (c ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  ((Z.quot (a * b) c) = (Pos_Div ((a * b)) (c) ((0 : Int))))

noncomputable def div_test_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((Z.quot (a * b) c) < (0 : Int))) (PreH2 : (c ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Pos_Div ((a * b)) (c) ((0 : Int)))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((Z.quot (a * b) c) < (0 : Int))) (PreH2 : (c ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Pos_Div ((a * b)) (c) ((0 : Int)))) ”
  &&  emp
)

noncomputable def div_test_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((Z.quot (a * b) c) < (0 : Int))) (PreH2 : (c ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  ((0 : Int) = (Pos_Div ((a * b)) (c) ((0 : Int))))

noncomputable def div_test_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (c = (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Pos_Div ((a * b)) (c) ((0 : Int)))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (c = (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Pos_Div ((a * b)) ((0 : Int)) ((0 : Int)))) ”
  &&  emp
)

noncomputable def div_test_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.simple_arith.div_test_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (c = (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((0 : Int) = (Pos_Div ((a * b)) ((0 : Int)) ((0 : Int))))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_div_test_safety_wit_1 : div_test_safety_wit_1 (programVariables := programVariables)
  proof_of_div_test_safety_wit_2 : div_test_safety_wit_2 (programVariables := programVariables)
  proof_of_div_test_safety_wit_3 : div_test_safety_wit_3 (programVariables := programVariables)
  proof_of_div_test_safety_wit_4 : div_test_safety_wit_4 (programVariables := programVariables)
  proof_of_div_test_safety_wit_5 : div_test_safety_wit_5 (programVariables := programVariables)
  proof_of_div_test_safety_wit_6 : div_test_safety_wit_6 (programVariables := programVariables)
  proof_of_div_test_return_wit_1 : div_test_return_wit_1 (programVariables := programVariables)
  proof_of_div_test_return_wit_2 : div_test_return_wit_2 (programVariables := programVariables)
  proof_of_div_test_return_wit_3 : div_test_return_wit_3 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal
