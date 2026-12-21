import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program
import SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance linear_modular_inverse_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def linear_modular_inverse_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (inverse : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "inverse" ) )) # Ptr |-> (inverse))
  ** (intArray.undef_seg inverse 1 p)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def linear_modular_inverse_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (inverse : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "inverse" ) )) # Ptr |-> (inverse))
  ** (intArray.undef_seg inverse 1 p)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def linear_modular_inverse_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (inverse : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (((inverse + (1 * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg inverse (1 + 1) p)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "inverse" ) )) # Ptr |-> (inverse))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def linear_modular_inverse_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (inverse : Int) (values : (List Int)) (i : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p)) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Int) (values)) = (i - 1))) (PreH8 : (ModularInversePrefix p i values)) ,
  ((( &( "quotient" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "inverse" ) )) # Ptr |-> (inverse))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg inverse 1 i values)
  ** (intArray.undef_seg inverse i p)
|--
  “ ((p ≠ (INT_MIN)) ∨ (i ≠ (-1))) ” &&
  “ (i ≠ (0 : Int)) ”

noncomputable def linear_modular_inverse_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (inverse : Int) (values : (List Int)) (i : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p)) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Int) (values)) = (i - 1))) (PreH8 : (ModularInversePrefix p i values)) ,
  ((( &( "remainder" ) )) # Int |->_)
  ** ((( &( "quotient" ) )) # Int |-> ((Z.quot p i)))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "inverse" ) )) # Ptr |-> (inverse))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg inverse 1 i values)
  ** (intArray.undef_seg inverse i p)
|--
  “ ((p ≠ (INT_MIN)) ∨ (i ≠ (-1))) ” &&
  “ (i ≠ (0 : Int)) ”

noncomputable def linear_modular_inverse_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (inverse : Int) (values : (List Int)) (i : Int) (quotient : Int) (remainder : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (Z.quot p i))) (PreH7 : (remainder = (Z.rem p i))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : ((0 : Int) < (p - quotient))) (PreH11 : ((p - quotient) < p)) (PreH12 : ((0 : Int) < (Znth (remainder - 1) values (0 : Int)))) (PreH13 : ((Znth (remainder - 1) values (0 : Int)) < p)) (PreH14 : (((@Zlength Int) (values)) = (i - 1))) (PreH15 : (ModularInversePrefix p i values)) ,
  (intArray.seg inverse 1 i values)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "inverse" ) )) # Ptr |-> (inverse))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "quotient" ) )) # Int |-> (quotient))
  ** ((( &( "remainder" ) )) # Int |-> (remainder))
  ** (intArray.undef_seg inverse i p)
|--
  “ ((((p - quotient) * (Znth (remainder - 1) values (0 : Int))) ≠ (INT_MIN)) ∨ (p ≠ (-1))) ” &&
  “ (p ≠ (0 : Int)) ”

noncomputable def linear_modular_inverse_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (inverse : Int) (values : (List Int)) (i : Int) (quotient : Int) (remainder : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (Z.quot p i))) (PreH7 : (remainder = (Z.rem p i))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : ((0 : Int) < (p - quotient))) (PreH11 : ((p - quotient) < p)) (PreH12 : ((0 : Int) < (Znth (remainder - 1) values (0 : Int)))) (PreH13 : ((Znth (remainder - 1) values (0 : Int)) < p)) (PreH14 : (((@Zlength Int) (values)) = (i - 1))) (PreH15 : (ModularInversePrefix p i values)) ,
  (intArray.seg inverse 1 i values)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "inverse" ) )) # Ptr |-> (inverse))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "quotient" ) )) # Int |-> (quotient))
  ** ((( &( "remainder" ) )) # Int |-> (remainder))
  ** (intArray.undef_seg inverse i p)
|--
  “ (((p - quotient) * (Znth (remainder - 1) values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((p - quotient) * (Znth (remainder - 1) values (0 : Int)))) ”

noncomputable def linear_modular_inverse_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (inverse : Int) (values : (List Int)) (i : Int) (quotient : Int) (remainder : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (Z.quot p i))) (PreH7 : (remainder = (Z.rem p i))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : ((0 : Int) < (p - quotient))) (PreH11 : ((p - quotient) < p)) (PreH12 : ((0 : Int) < (Znth (remainder - 1) values (0 : Int)))) (PreH13 : ((Znth (remainder - 1) values (0 : Int)) < p)) (PreH14 : (((@Zlength Int) (values)) = (i - 1))) (PreH15 : (ModularInversePrefix p i values)) ,
  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "inverse" ) )) # Ptr |-> (inverse))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "quotient" ) )) # Int |-> (quotient))
  ** ((( &( "remainder" ) )) # Int |-> (remainder))
  ** (intArray.seg inverse 1 i values)
  ** (intArray.undef_seg inverse i p)
|--
  “ ((p - quotient) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p - quotient)) ”

noncomputable def linear_modular_inverse_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (inverse : Int) (values : (List Int)) (i : Int) (quotient : Int) (remainder : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (Z.quot p i))) (PreH7 : (remainder = (Z.rem p i))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : ((0 : Int) < (p - quotient))) (PreH11 : ((p - quotient) < p)) (PreH12 : ((0 : Int) < (Znth (remainder - 1) values (0 : Int)))) (PreH13 : ((Znth (remainder - 1) values (0 : Int)) < p)) (PreH14 : (((@Zlength Int) (values)) = (i - 1))) (PreH15 : (ModularInversePrefix p i values)) ,
  (intArray.seg inverse 1 (i + 1) (values ++ ((Z.rem ((p - quotient) * (Znth (remainder - 1) values (0 : Int))) p) :: (@List.nil Int))))
  ** (intArray.undef_seg inverse (i + 1) p)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "inverse" ) )) # Ptr |-> (inverse))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def linear_modular_inverse_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (inverse : Int) (values : (List Int)) (i : Int) (quotient : Int) (remainder : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (Z.quot p i))) (PreH7 : (remainder = (Z.rem p i))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : ((0 : Int) < (p - quotient))) (PreH11 : ((p - quotient) < p)) (PreH12 : ((0 : Int) < (Znth (remainder - 1) values (0 : Int)))) (PreH13 : ((Znth (remainder - 1) values (0 : Int)) < p)) (PreH14 : (((@Zlength Int) (values)) = (i - 1))) (PreH15 : (ModularInversePrefix p i values)) ,
  (intArray.seg inverse 1 (i + 1) (values ++ ((Z.rem ((p - quotient) * (Znth (remainder - 1) values (0 : Int))) p) :: (@List.nil Int))))
  ** (intArray.undef_seg inverse (i + 1) p)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "inverse" ) )) # Ptr |-> (inverse))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def linear_modular_inverse_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (p : Int) (inverse : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) ,
  (((inverse + (1 * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg inverse (1 + 1) p)
|--
  EX values : (List Int),
  “ (PrimeForLinearInverse p) ” &&
  “ (2 <= p) ” &&
  “ (p <= 46340) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= p) ” &&
  “ (((@Zlength Int) (values)) = (2 - 1)) ” &&
  “ (ModularInversePrefix p 2 values) ”
  &&  (intArray.seg inverse 1 2 values)
  ** (intArray.undef_seg inverse 2 p)
) ∨
(
forall (p : Int) (inverse : Int) ,
forall (PreH1 : (1 <= INT_MAX)) (PreH2 : (1 >= INT_MIN)) (PreH3 : (PrimeForLinearInverse p)) (PreH4 : (2 <= p)) (PreH5 : (p <= 46340)) ,
  (((inverse + (1 * sizeof(INT)))) # Int |-> (1))
|--
  EX values : (List Int),
  “ (PrimeForLinearInverse p) ” &&
  “ (2 <= p) ” &&
  “ (p <= 46340) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= p) ” &&
  “ (((@Zlength Int) (values)) = (2 - 1)) ” &&
  “ (ModularInversePrefix p 2 values) ”
  &&  (intArray.seg inverse 1 2 values)
)

noncomputable def linear_modular_inverse_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (p : Int) (inverse : Int) (values : (List Int)) (i : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p)) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Int) (values)) = (i - 1))) (PreH8 : (ModularInversePrefix p i values)) ,
  (intArray.seg inverse 1 i values)
  ** (intArray.undef_seg inverse i p)
|--
  EX values_2 : (List Int),
  “ (PrimeForLinearInverse p) ” &&
  “ (2 <= p) ” &&
  “ (p <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i < p) ” &&
  “ ((Z.quot p i) = (Z.quot p i)) ” &&
  “ ((Z.rem p i) = (Z.rem p i)) ” &&
  “ (1 <= (Z.rem p i)) ” &&
  “ ((Z.rem p i) < i) ” &&
  “ ((0 : Int) < (p - (Z.quot p i))) ” &&
  “ ((p - (Z.quot p i)) < p) ” &&
  “ ((0 : Int) < (Znth ((Z.rem p i) - 1) values_2 (0 : Int))) ” &&
  “ ((Znth ((Z.rem p i) - 1) values_2 (0 : Int)) < p) ” &&
  “ (((@Zlength Int) (values_2)) = (i - 1)) ” &&
  “ (ModularInversePrefix p i values_2) ”
  &&  (intArray.seg inverse 1 i values_2)
  ** (intArray.undef_seg inverse i p)
) ∨
(
forall (p : Int) (values : (List Int)) (i : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p)) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Int) (values)) = (i - 1))) (PreH8 : (ModularInversePrefix p i values)) ,
  TT && emp 
|--
  “ ((Znth ((Z.rem p i) - 1) values (0 : Int)) < p) ” &&
  “ ((0 : Int) < (Znth ((Z.rem p i) - 1) values (0 : Int))) ” &&
  “ ((p - (Z.quot p i)) < p) ” &&
  “ ((0 : Int) < (p - (Z.quot p i))) ” &&
  “ ((Z.rem p i) < i) ” &&
  “ (1 <= (Z.rem p i)) ”
  &&  emp
)

noncomputable def linear_modular_inverse_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (values : (List Int)) (i : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p)) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Int) (values)) = (i - 1))) (PreH8 : (ModularInversePrefix p i values)) ,
  ((Znth ((Z.rem p i) - 1) values (0 : Int)) < p)

noncomputable def linear_modular_inverse_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (values : (List Int)) (i : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p)) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Int) (values)) = (i - 1))) (PreH8 : (ModularInversePrefix p i values)) ,
  ((0 : Int) < (Znth ((Z.rem p i) - 1) values (0 : Int)))

noncomputable def linear_modular_inverse_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (values : (List Int)) (i : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p)) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Int) (values)) = (i - 1))) (PreH8 : (ModularInversePrefix p i values)) ,
  ((p - (Z.quot p i)) < p)

noncomputable def linear_modular_inverse_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (values : (List Int)) (i : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p)) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Int) (values)) = (i - 1))) (PreH8 : (ModularInversePrefix p i values)) ,
  ((0 : Int) < (p - (Z.quot p i)))

noncomputable def linear_modular_inverse_entail_wit_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (values : (List Int)) (i : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p)) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Int) (values)) = (i - 1))) (PreH8 : (ModularInversePrefix p i values)) ,
  ((Z.rem p i) < i)

noncomputable def linear_modular_inverse_entail_wit_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (values : (List Int)) (i : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p)) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Int) (values)) = (i - 1))) (PreH8 : (ModularInversePrefix p i values)) ,
  (1 <= (Z.rem p i))

noncomputable def linear_modular_inverse_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (p : Int) (inverse : Int) (values : (List Int)) (i : Int) (quotient : Int) (remainder : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (Z.quot p i))) (PreH7 : (remainder = (Z.rem p i))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : ((0 : Int) < (p - quotient))) (PreH11 : ((p - quotient) < p)) (PreH12 : ((0 : Int) < (Znth (remainder - 1) values (0 : Int)))) (PreH13 : ((Znth (remainder - 1) values (0 : Int)) < p)) (PreH14 : (((@Zlength Int) (values)) = (i - 1))) (PreH15 : (ModularInversePrefix p i values)) ,
  (intArray.seg inverse 1 (i + 1) (values ++ ((Z.rem ((p - quotient) * (Znth (remainder - 1) values (0 : Int))) p) :: (@List.nil Int))))
  ** (intArray.undef_seg inverse (i + 1) p)
|--
  EX values_2 : (List Int),
  “ (PrimeForLinearInverse p) ” &&
  “ (2 <= p) ” &&
  “ (p <= 46340) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= p) ” &&
  “ (((@Zlength Int) (values_2)) = ((i + 1) - 1)) ” &&
  “ (ModularInversePrefix p (i + 1) values_2) ”
  &&  (intArray.seg inverse 1 (i + 1) values_2)
  ** (intArray.undef_seg inverse (i + 1) p)
) ∨
(
forall (p : Int) (values : (List Int)) (i : Int) (quotient : Int) (remainder : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (Z.quot p i))) (PreH7 : (remainder = (Z.rem p i))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : ((0 : Int) < (p - quotient))) (PreH11 : ((p - quotient) < p)) (PreH12 : ((0 : Int) < (Znth (remainder - 1) values (0 : Int)))) (PreH13 : ((Znth (remainder - 1) values (0 : Int)) < p)) (PreH14 : (((@Zlength Int) (values)) = (i - 1))) (PreH15 : (ModularInversePrefix p i values)) ,
  TT && emp 
|--
  “ (ModularInversePrefix p (i + 1) (values ++ ((Z.rem ((p - (Z.quot p i)) * (Znth ((Z.rem p i) - 1) values (0 : Int))) p) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((values ++ ((Z.rem ((p - (Z.quot p i)) * (Znth ((Z.rem p i) - 1) values (0 : Int))) p) :: (@List.nil Int))))) = ((i + 1) - 1)) ”
  &&  emp
)

noncomputable def linear_modular_inverse_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (values : (List Int)) (i : Int) (quotient : Int) (remainder : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (Z.quot p i))) (PreH7 : (remainder = (Z.rem p i))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : ((0 : Int) < (p - quotient))) (PreH11 : ((p - quotient) < p)) (PreH12 : ((0 : Int) < (Znth (remainder - 1) values (0 : Int)))) (PreH13 : ((Znth (remainder - 1) values (0 : Int)) < p)) (PreH14 : (((@Zlength Int) (values)) = (i - 1))) (PreH15 : (ModularInversePrefix p i values)) ,
  (ModularInversePrefix p (i + 1) (values ++ ((Z.rem ((p - (Z.quot p i)) * (Znth ((Z.rem p i) - 1) values (0 : Int))) p) :: (@List.nil Int))))

noncomputable def linear_modular_inverse_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (values : (List Int)) (i : Int) (quotient : Int) (remainder : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (Z.quot p i))) (PreH7 : (remainder = (Z.rem p i))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : ((0 : Int) < (p - quotient))) (PreH11 : ((p - quotient) < p)) (PreH12 : ((0 : Int) < (Znth (remainder - 1) values (0 : Int)))) (PreH13 : ((Znth (remainder - 1) values (0 : Int)) < p)) (PreH14 : (((@Zlength Int) (values)) = (i - 1))) (PreH15 : (ModularInversePrefix p i values)) ,
  (((@Zlength Int) ((values ++ ((Z.rem ((p - (Z.quot p i)) * (Znth ((Z.rem p i) - 1) values (0 : Int))) p) :: (@List.nil Int))))) = ((i + 1) - 1))

noncomputable def linear_modular_inverse_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (p : Int) (inverse : Int) (values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (PrimeForLinearInverse p)) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Int) (values)) = (i - 1))) (PreH8 : (ModularInversePrefix p i values)) ,
  (intArray.seg inverse 1 i values)
  ** (intArray.undef_seg inverse i p)
|--
  EX values_2 : (List Int),
  “ (ModularInversePrefix p p values_2) ”
  &&  (intArray.seg inverse 1 p values_2)
) ∨
(
forall (p : Int) (inverse : Int) (values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (PrimeForLinearInverse p)) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Int) (values)) = (i - 1))) (PreH8 : (ModularInversePrefix p i values)) ,
  (intArray.seg inverse 1 i values)
|--
  EX values_2 : (List Int),
  “ (ModularInversePrefix p p values_2) ”
  &&  (intArray.seg inverse 1 p values_2)
)

noncomputable def linear_modular_inverse_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (inverse : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) ,
  (intArray.undef_seg inverse 1 p)
|--
  “ (PrimeForLinearInverse p) ” &&
  “ (2 <= p) ” &&
  “ (p <= 46340) ”
  &&  (((inverse + (1 * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg inverse (1 + 1) p)

noncomputable def linear_modular_inverse_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (inverse : Int) (values : (List Int)) (i : Int) (quotient : Int) (remainder : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (Z.quot p i))) (PreH7 : (remainder = (Z.rem p i))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : ((0 : Int) < (p - quotient))) (PreH11 : ((p - quotient) < p)) (PreH12 : ((0 : Int) < (Znth (remainder - 1) values (0 : Int)))) (PreH13 : ((Znth (remainder - 1) values (0 : Int)) < p)) (PreH14 : (((@Zlength Int) (values)) = (i - 1))) (PreH15 : (ModularInversePrefix p i values)) ,
  (intArray.seg inverse 1 i values)
  ** (intArray.undef_seg inverse i p)
|--
  “ (PrimeForLinearInverse p) ” &&
  “ (2 <= p) ” &&
  “ (p <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i < p) ” &&
  “ (quotient = (Z.quot p i)) ” &&
  “ (remainder = (Z.rem p i)) ” &&
  “ (1 <= remainder) ” &&
  “ (remainder < i) ” &&
  “ ((0 : Int) < (p - quotient)) ” &&
  “ ((p - quotient) < p) ” &&
  “ ((0 : Int) < (Znth (remainder - 1) values (0 : Int))) ” &&
  “ ((Znth (remainder - 1) values (0 : Int)) < p) ” &&
  “ (((@Zlength Int) (values)) = (i - 1)) ” &&
  “ (ModularInversePrefix p i values) ”
  &&  (((inverse + (remainder * sizeof(INT)))) # Int |-> ((Znth (remainder - 1) values (0 : Int))))
  ** (intArray.missing_i inverse remainder 1 i values)
  ** (intArray.undef_seg inverse i p)

noncomputable def linear_modular_inverse_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) (inverse : Int) (values : (List Int)) (i : Int) (quotient : Int) (remainder : Int) ,
forall (PreH1 : (PrimeForLinearInverse p)) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (Z.quot p i))) (PreH7 : (remainder = (Z.rem p i))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : ((0 : Int) < (p - quotient))) (PreH11 : ((p - quotient) < p)) (PreH12 : ((0 : Int) < (Znth (remainder - 1) values (0 : Int)))) (PreH13 : ((Znth (remainder - 1) values (0 : Int)) < p)) (PreH14 : (((@Zlength Int) (values)) = (i - 1))) (PreH15 : (ModularInversePrefix p i values)) ,
  (intArray.seg inverse 1 i values)
  ** (intArray.undef_seg inverse i p)
|--
  “ (PrimeForLinearInverse p) ” &&
  “ (2 <= p) ” &&
  “ (p <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i < p) ” &&
  “ (quotient = (Z.quot p i)) ” &&
  “ (remainder = (Z.rem p i)) ” &&
  “ (1 <= remainder) ” &&
  “ (remainder < i) ” &&
  “ ((0 : Int) < (p - quotient)) ” &&
  “ ((p - quotient) < p) ” &&
  “ ((0 : Int) < (Znth (remainder - 1) values (0 : Int))) ” &&
  “ ((Znth (remainder - 1) values (0 : Int)) < p) ” &&
  “ (((@Zlength Int) (values)) = (i - 1)) ” &&
  “ (ModularInversePrefix p i values) ”
  &&  (((inverse + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg inverse (i + 1) p)
  ** (intArray.seg inverse 1 i values)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_linear_modular_inverse_safety_wit_1 : linear_modular_inverse_safety_wit_1 (programVariables := programVariables)
  proof_of_linear_modular_inverse_safety_wit_2 : linear_modular_inverse_safety_wit_2 (programVariables := programVariables)
  proof_of_linear_modular_inverse_safety_wit_3 : linear_modular_inverse_safety_wit_3 (programVariables := programVariables)
  proof_of_linear_modular_inverse_safety_wit_4 : linear_modular_inverse_safety_wit_4 (programVariables := programVariables)
  proof_of_linear_modular_inverse_safety_wit_5 : linear_modular_inverse_safety_wit_5 (programVariables := programVariables)
  proof_of_linear_modular_inverse_safety_wit_6 : linear_modular_inverse_safety_wit_6 (programVariables := programVariables)
  proof_of_linear_modular_inverse_safety_wit_7 : linear_modular_inverse_safety_wit_7 (programVariables := programVariables)
  proof_of_linear_modular_inverse_safety_wit_8 : linear_modular_inverse_safety_wit_8 (programVariables := programVariables)
  proof_of_linear_modular_inverse_safety_wit_9 : linear_modular_inverse_safety_wit_9 (programVariables := programVariables)
  proof_of_linear_modular_inverse_safety_wit_10 : linear_modular_inverse_safety_wit_10 (programVariables := programVariables)
  proof_of_linear_modular_inverse_partial_solve_wit_1 : linear_modular_inverse_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_linear_modular_inverse_partial_solve_wit_2 : linear_modular_inverse_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_linear_modular_inverse_partial_solve_wit_3 : linear_modular_inverse_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_linear_modular_inverse_entail_wit_1 : linear_modular_inverse_entail_wit_1 (programVariables := programVariables)
  proof_of_linear_modular_inverse_entail_wit_2 : linear_modular_inverse_entail_wit_2 (programVariables := programVariables)
  proof_of_linear_modular_inverse_entail_wit_3 : linear_modular_inverse_entail_wit_3 (programVariables := programVariables)
  proof_of_linear_modular_inverse_return_wit_1 : linear_modular_inverse_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_goal
