import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program
import SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program_spec
import SimpleC.EE.QCP_demos_LLM.simple_arith.test_prime_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance test_prime_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def test_prime_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x <= 1000000000)) ,
  ((( &( "x" ) )) # UInt |-> (x))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def test_prime_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x < 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  ((( &( "x" ) )) # UInt |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def test_prime_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x >= 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "x" ) )) # UInt |-> (x))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def test_prime_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : (d < x)) (PreH2 : (2 <= d)) (PreH3 : (d <= x)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ¬((HasFactorBetween x 2 d))) ,
  ((( &( "x" ) )) # UInt |-> (x))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (d ≠ (0 : Int)) ”

noncomputable def test_prime_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : (d < x)) (PreH2 : (2 <= d)) (PreH3 : (d <= x)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ¬((HasFactorBetween x 2 d))) ,
  ((( &( "x" ) )) # UInt |-> (x))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def test_prime_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) = (0 : Int))) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  ((( &( "x" ) )) # UInt |-> (x))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def test_prime_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) ≠ (0 : Int))) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  ((( &( "x" ) )) # UInt |-> (x))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ ((d + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d + 1)) ”

noncomputable def test_prime_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) ≠ (0 : Int))) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  ((( &( "x" ) )) # UInt |-> (x))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_prime_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : (d >= x)) (PreH2 : (2 <= d)) (PreH3 : (d <= x)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ¬((HasFactorBetween x 2 d))) ,
  ((( &( "x" ) )) # UInt |-> (x))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_prime_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) ,
forall (PreH1 : (x >= 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  TT && emp 
|--
  “ (2 <= 2) ” &&
  “ (2 <= x) ” &&
  “ (2 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ ¬((HasFactorBetween x 2 2)) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x >= 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  TT && emp 
|--
  “ ¬((HasFactorBetween x 2 2)) ”
  &&  emp
)

noncomputable def test_prime_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x >= 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  ¬((HasFactorBetween x 2 2))

noncomputable def test_prime_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) ≠ (0 : Int))) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  TT && emp 
|--
  “ (2 <= (d + 1)) ” &&
  “ ((d + 1) <= x) ” &&
  “ (2 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ ¬((HasFactorBetween x 2 (d + 1))) ”
  &&  emp
) ∨
(
forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) ≠ (0 : Int))) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  TT && emp 
|--
  “ ¬((HasFactorBetween x 2 (d + 1))) ”
  &&  emp
)

noncomputable def test_prime_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) ≠ (0 : Int))) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  ¬((HasFactorBetween x 2 (d + 1)))

noncomputable def test_prime_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (d : Int) ,
forall (PreH1 : (d >= x)) (PreH2 : (2 <= d)) (PreH3 : (d <= x)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ¬((HasFactorBetween x 2 d))) ,
  TT && emp 
|--
  “ (1 = 1) ” &&
  “ (prime x) ”
  &&  emp
) ∨
(
forall (x : Int) (d : Int) ,
forall (PreH1 : (d >= x)) (PreH2 : (2 <= d)) (PreH3 : (d <= x)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ¬((HasFactorBetween x 2 d))) ,
  TT && emp 
|--
  “ (prime x) ”
  &&  emp
)

noncomputable def test_prime_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : (d >= x)) (PreH2 : (2 <= d)) (PreH3 : (d <= x)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ¬((HasFactorBetween x 2 d))) ,
  (prime x)

noncomputable def test_prime_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) = (0 : Int))) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((prime x)) ”
  &&  emp
) ∨
(
forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) = (0 : Int))) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  TT && emp 
|--
  “ ¬((prime x)) ”
  &&  emp
)

noncomputable def test_prime_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) = (0 : Int))) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  ¬((prime x))

noncomputable def test_prime_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) ,
forall (PreH1 : (x < 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((prime x)) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x < 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  TT && emp 
|--
  “ ¬((prime x)) ”
  &&  emp
)

noncomputable def test_prime_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x < 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  ¬((prime x))

noncomputable def test_prime_sqrt_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x <= 1000000000)) ,
  ((( &( "x" ) )) # UInt |-> (x))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def test_prime_sqrt_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x < 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  ((( &( "x" ) )) # UInt |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def test_prime_sqrt_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x >= 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "x" ) )) # UInt |-> (x))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def test_prime_sqrt_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : (2 <= d)) (PreH2 : (d <= 31624)) (PreH3 : (2 <= x)) (PreH4 : (x <= 1000000000)) (PreH5 : ¬((HasFactorBetween x 2 d))) ,
  ((( &( "x" ) )) # UInt |-> (x))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ ((d * d) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d * d)) ”

noncomputable def test_prime_sqrt_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : ((d * d) <= x)) (PreH2 : (2 <= d)) (PreH3 : (d <= 31624)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ¬((HasFactorBetween x 2 d))) ,
  ((( &( "x" ) )) # UInt |-> (x))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (d ≠ (0 : Int)) ”

noncomputable def test_prime_sqrt_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : ((d * d) <= x)) (PreH2 : (2 <= d)) (PreH3 : (d <= 31624)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ¬((HasFactorBetween x 2 d))) ,
  ((( &( "x" ) )) # UInt |-> (x))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def test_prime_sqrt_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) = (0 : Int))) (PreH2 : ((d * d) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  ((( &( "x" ) )) # UInt |-> (x))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def test_prime_sqrt_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) ≠ (0 : Int))) (PreH2 : ((d * d) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  ((( &( "x" ) )) # UInt |-> (x))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ ((d + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d + 1)) ”

noncomputable def test_prime_sqrt_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) ≠ (0 : Int))) (PreH2 : ((d * d) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  ((( &( "x" ) )) # UInt |-> (x))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_prime_sqrt_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : ((d * d) > x)) (PreH2 : (2 <= d)) (PreH3 : (d <= 31624)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ¬((HasFactorBetween x 2 d))) ,
  ((( &( "x" ) )) # UInt |-> (x))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_prime_sqrt_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) ,
forall (PreH1 : (x >= 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  TT && emp 
|--
  “ (2 <= 2) ” &&
  “ (2 <= 31624) ” &&
  “ (2 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ ¬((HasFactorBetween x 2 2)) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x >= 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  TT && emp 
|--
  “ ¬((HasFactorBetween x 2 2)) ”
  &&  emp
)

noncomputable def test_prime_sqrt_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x >= 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  ¬((HasFactorBetween x 2 2))

noncomputable def test_prime_sqrt_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) ≠ (0 : Int))) (PreH2 : ((d * d) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  TT && emp 
|--
  “ (2 <= (d + 1)) ” &&
  “ ((d + 1) <= 31624) ” &&
  “ (2 <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ ¬((HasFactorBetween x 2 (d + 1))) ”
  &&  emp
) ∨
(
forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) ≠ (0 : Int))) (PreH2 : ((d * d) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  TT && emp 
|--
  “ ¬((HasFactorBetween x 2 (d + 1))) ”
  &&  emp
)

noncomputable def test_prime_sqrt_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) ≠ (0 : Int))) (PreH2 : ((d * d) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  ¬((HasFactorBetween x 2 (d + 1)))

noncomputable def test_prime_sqrt_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (d : Int) ,
forall (PreH1 : ((d * d) > x)) (PreH2 : (2 <= d)) (PreH3 : (d <= 31624)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ¬((HasFactorBetween x 2 d))) ,
  TT && emp 
|--
  “ (1 = 1) ” &&
  “ (prime x) ”
  &&  emp
) ∨
(
forall (x : Int) (d : Int) ,
forall (PreH1 : ((d * d) > x)) (PreH2 : (2 <= d)) (PreH3 : (d <= 31624)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ¬((HasFactorBetween x 2 d))) ,
  TT && emp 
|--
  “ (prime x) ”
  &&  emp
)

noncomputable def test_prime_sqrt_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : ((d * d) > x)) (PreH2 : (2 <= d)) (PreH3 : (d <= 31624)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ¬((HasFactorBetween x 2 d))) ,
  (prime x)

noncomputable def test_prime_sqrt_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) = (0 : Int))) (PreH2 : ((d * d) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((prime x)) ”
  &&  emp
) ∨
(
forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) = (0 : Int))) (PreH2 : ((d * d) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  TT && emp 
|--
  “ ¬((prime x)) ”
  &&  emp
)

noncomputable def test_prime_sqrt_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (d : Int) ,
forall (PreH1 : ((Z.rem x d) = (0 : Int))) (PreH2 : ((d * d) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ¬((HasFactorBetween x 2 d))) ,
  ¬((prime x))

noncomputable def test_prime_sqrt_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) ,
forall (PreH1 : (x < 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((prime x)) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x < 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  TT && emp 
|--
  “ ¬((prime x)) ”
  &&  emp
)

noncomputable def test_prime_sqrt_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.test_prime_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x < 2)) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000)) ,
  ¬((prime x))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_test_prime_safety_wit_1 : test_prime_safety_wit_1 (programVariables := programVariables)
  proof_of_test_prime_safety_wit_2 : test_prime_safety_wit_2 (programVariables := programVariables)
  proof_of_test_prime_safety_wit_3 : test_prime_safety_wit_3 (programVariables := programVariables)
  proof_of_test_prime_safety_wit_4 : test_prime_safety_wit_4 (programVariables := programVariables)
  proof_of_test_prime_safety_wit_5 : test_prime_safety_wit_5 (programVariables := programVariables)
  proof_of_test_prime_safety_wit_6 : test_prime_safety_wit_6 (programVariables := programVariables)
  proof_of_test_prime_safety_wit_7 : test_prime_safety_wit_7 (programVariables := programVariables)
  proof_of_test_prime_safety_wit_8 : test_prime_safety_wit_8 (programVariables := programVariables)
  proof_of_test_prime_safety_wit_9 : test_prime_safety_wit_9 (programVariables := programVariables)
  proof_of_test_prime_sqrt_safety_wit_1 : test_prime_sqrt_safety_wit_1 (programVariables := programVariables)
  proof_of_test_prime_sqrt_safety_wit_2 : test_prime_sqrt_safety_wit_2 (programVariables := programVariables)
  proof_of_test_prime_sqrt_safety_wit_3 : test_prime_sqrt_safety_wit_3 (programVariables := programVariables)
  proof_of_test_prime_sqrt_safety_wit_4 : test_prime_sqrt_safety_wit_4 (programVariables := programVariables)
  proof_of_test_prime_sqrt_safety_wit_5 : test_prime_sqrt_safety_wit_5 (programVariables := programVariables)
  proof_of_test_prime_sqrt_safety_wit_6 : test_prime_sqrt_safety_wit_6 (programVariables := programVariables)
  proof_of_test_prime_sqrt_safety_wit_7 : test_prime_sqrt_safety_wit_7 (programVariables := programVariables)
  proof_of_test_prime_sqrt_safety_wit_8 : test_prime_sqrt_safety_wit_8 (programVariables := programVariables)
  proof_of_test_prime_sqrt_safety_wit_9 : test_prime_sqrt_safety_wit_9 (programVariables := programVariables)
  proof_of_test_prime_sqrt_safety_wit_10 : test_prime_sqrt_safety_wit_10 (programVariables := programVariables)
  proof_of_test_prime_entail_wit_1 : test_prime_entail_wit_1 (programVariables := programVariables)
  proof_of_test_prime_entail_wit_2 : test_prime_entail_wit_2 (programVariables := programVariables)
  proof_of_test_prime_return_wit_1 : test_prime_return_wit_1 (programVariables := programVariables)
  proof_of_test_prime_return_wit_2 : test_prime_return_wit_2 (programVariables := programVariables)
  proof_of_test_prime_return_wit_3 : test_prime_return_wit_3 (programVariables := programVariables)
  proof_of_test_prime_sqrt_entail_wit_1 : test_prime_sqrt_entail_wit_1 (programVariables := programVariables)
  proof_of_test_prime_sqrt_entail_wit_2 : test_prime_sqrt_entail_wit_2 (programVariables := programVariables)
  proof_of_test_prime_sqrt_return_wit_1 : test_prime_sqrt_return_wit_1 (programVariables := programVariables)
  proof_of_test_prime_sqrt_return_wit_2 : test_prime_sqrt_return_wit_2 (programVariables := programVariables)
  proof_of_test_prime_sqrt_return_wit_3 : test_prime_sqrt_return_wit_3 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.test_prime_goal
