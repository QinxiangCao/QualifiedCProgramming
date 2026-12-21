import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program
import SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance modular_mul_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def modular_mul_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (((0 : Int) - modulus) < a)) (PreH2 : (a < modulus)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : ((0 : Int) < modulus)) (PreH6 : ((modulus * 2) <= INT_MAX)) ,
  ((( &( "res" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def modular_mul_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (((0 : Int) - modulus) < a)) (PreH2 : (a < modulus)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : ((0 : Int) < modulus)) (PreH6 : ((modulus * 2) <= INT_MAX)) ,
  ((( &( "flag" ) )) # Int |->_)
  ** ((( &( "res" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modular_mul_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (((0 : Int) - modulus) < a)) (PreH2 : (a < modulus)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : ((0 : Int) < modulus)) (PreH6 : ((modulus * 2) <= INT_MAX)) ,
  ((( &( "flag" ) )) # Int |-> (1))
  ** ((( &( "res" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def modular_mul_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b < (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  ((( &( "flag" ) )) # Int |-> (1))
  ** ((( &( "res" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ (b ≠ (INT_MIN)) ”

noncomputable def modular_mul_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b < (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  ((( &( "flag" ) )) # Int |-> (1))
  ** ((( &( "res" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> ((-b)))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def modular_mul_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b < (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  ((( &( "flag" ) )) # Int |-> (1))
  ** ((( &( "res" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> ((-b)))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modular_mul_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((0 : Int) < modulus)) (PreH2 : ((modulus * 2) <= INT_MAX)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= INT_MAX)) (PreH5 : (flag = ((0 : Int) - 1))) (PreH6 : (((0 : Int) - modulus) < a_2)) (PreH7 : (a_2 < modulus)) (PreH8 : (((0 : Int) - modulus) < res)) (PreH9 : (res < modulus)) (PreH10 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def modular_mul_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((0 : Int) < modulus)) (PreH2 : ((modulus * 2) <= INT_MAX)) (PreH3 : ((0 : Int) <= b_2)) (PreH4 : (b_2 <= INT_MAX)) (PreH5 : (flag = 1)) (PreH6 : (((0 : Int) - modulus) < a_2)) (PreH7 : (a_2 < modulus)) (PreH8 : (((0 : Int) - modulus) < res)) (PreH9 : (res < modulus)) (PreH10 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def modular_mul_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = ((0 : Int) - 1))) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = ((0 : Int) - 1))) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_mul_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_mul_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = ((0 : Int) - 1))) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modular_mul_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 > (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modular_mul_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (((res + a_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((res + a_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (res + a_2)) ”

noncomputable def modular_mul_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (((res + a_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((res + a_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (res + a_2)) ”

noncomputable def modular_mul_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_mul_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_mul_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_mul_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((b_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_mul_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ (((a_2 + a_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ ((a_2 + a_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (a_2 + a_2)) ”

noncomputable def modular_mul_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ (((a_2 + a_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> ((Z.rem (res + a_2) modulus)))
|--
  “ ((a_2 + a_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (a_2 + a_2)) ”

noncomputable def modular_mul_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (((a_2 + a_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((a_2 + a_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (a_2 + a_2)) ”

noncomputable def modular_mul_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ (((a_2 + a_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_mul_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> ((Z.quot b_2 2)))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((a_2 + a_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (a_2 + a_2)) ”

noncomputable def modular_mul_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((res * flag) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (res * flag)) ”

noncomputable def modular_mul_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = ((0 : Int) - 1))) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "b" ) )) # Int |-> (b_2))
  ** ((( &( "flag" ) )) # Int |-> (flag))
  ** ((( &( "a" ) )) # Int |-> (a_2))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((res * flag) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (res * flag)) ”

noncomputable def modular_mul_entail_wit_1_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b < (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) < modulus) ” &&
  “ ((modulus * 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (-b)) ” &&
  “ ((-b) <= INT_MAX) ” &&
  “ ((-1) = ((0 : Int) - 1)) ” &&
  “ (((0 : Int) - modulus) < a) ” &&
  “ (a < modulus) ” &&
  “ (((0 : Int) - modulus) < (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ (ModularMulProgress a b modulus a (-b) (0 : Int) (-1)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b < (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  TT && emp 
|--
  “ (ModularMulProgress a b modulus a (-b) (0 : Int) (-1)) ”
  &&  emp
)

noncomputable def modular_mul_entail_wit_1_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b < (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  (ModularMulProgress a b modulus a (-b) (0 : Int) (-1))

noncomputable def modular_mul_entail_wit_1_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b >= (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) < modulus) ” &&
  “ ((modulus * 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= INT_MAX) ” &&
  “ (1 = 1) ” &&
  “ (((0 : Int) - modulus) < a) ” &&
  “ (a < modulus) ” &&
  “ (((0 : Int) - modulus) < (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ (ModularMulProgress a b modulus a b (0 : Int) 1) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b >= (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  TT && emp 
|--
  “ (ModularMulProgress a b modulus a b (0 : Int) 1) ”
  &&  emp
)

noncomputable def modular_mul_entail_wit_1_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) ,
forall (PreH1 : (b >= (0 : Int))) (PreH2 : (((0 : Int) - modulus) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : ((0 : Int) < modulus)) (PreH7 : ((modulus * 2) <= INT_MAX)) ,
  (ModularMulProgress a b modulus a b (0 : Int) 1)

noncomputable def modular_mul_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ ((0 : Int) < modulus) ” &&
  “ ((modulus * 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ (flag = ((0 : Int) - 1)) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (res + a_2) modulus)) ” &&
  “ ((Z.rem (res + a_2) modulus) < modulus) ” &&
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) (Z.rem (res + a_2) modulus) flag) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) (Z.rem (res + a_2) modulus) ((0 : Int) - 1)) ” &&
  “ ((Z.rem (res + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (res + a_2) modulus)) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ”
  &&  emp
)

noncomputable def modular_mul_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) (Z.rem (res + a_2) modulus) ((0 : Int) - 1))

noncomputable def modular_mul_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.rem (res + a_2) modulus) < modulus)

noncomputable def modular_mul_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (((0 : Int) - modulus) < (Z.rem (res + a_2) modulus))

noncomputable def modular_mul_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.rem (a_2 + a_2) modulus) < modulus)

noncomputable def modular_mul_entail_wit_2_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus))

noncomputable def modular_mul_entail_wit_2_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.quot b_2 2) <= INT_MAX)

noncomputable def modular_mul_entail_wit_2_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((0 : Int) <= (Z.quot b_2 2))

noncomputable def modular_mul_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ ((0 : Int) < modulus) ” &&
  “ ((modulus * 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ (flag = 1) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (res + a_2) modulus)) ” &&
  “ ((Z.rem (res + a_2) modulus) < modulus) ” &&
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) (Z.rem (res + a_2) modulus) flag) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) (Z.rem (res + a_2) modulus) 1) ” &&
  “ ((Z.rem (res + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (res + a_2) modulus)) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ”
  &&  emp
)

noncomputable def modular_mul_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) (Z.rem (res + a_2) modulus) 1)

noncomputable def modular_mul_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.rem (res + a_2) modulus) < modulus)

noncomputable def modular_mul_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (((0 : Int) - modulus) < (Z.rem (res + a_2) modulus))

noncomputable def modular_mul_entail_wit_2_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.rem (a_2 + a_2) modulus) < modulus)

noncomputable def modular_mul_entail_wit_2_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus))

noncomputable def modular_mul_entail_wit_2_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.quot b_2 2) <= INT_MAX)

noncomputable def modular_mul_entail_wit_2_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) = 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((0 : Int) <= (Z.quot b_2 2))

noncomputable def modular_mul_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ ((0 : Int) < modulus) ” &&
  “ ((modulus * 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ (flag = ((0 : Int) - 1)) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < res) ” &&
  “ (res < modulus) ” &&
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) res flag) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) res ((0 : Int) - 1)) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ”
  &&  emp
)

noncomputable def modular_mul_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) res ((0 : Int) - 1))

noncomputable def modular_mul_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.rem (a_2 + a_2) modulus) < modulus)

noncomputable def modular_mul_entail_wit_2_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus))

noncomputable def modular_mul_entail_wit_2_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.quot b_2 2) <= INT_MAX)

noncomputable def modular_mul_entail_wit_2_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = ((0 : Int) - 1))) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((0 : Int) <= (Z.quot b_2 2))

noncomputable def modular_mul_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ ((0 : Int) < modulus) ” &&
  “ ((modulus * 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ (flag = 1) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < res) ” &&
  “ (res < modulus) ” &&
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) res flag) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) res 1) ” &&
  “ ((Z.rem (a_2 + a_2) modulus) < modulus) ” &&
  “ (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus)) ” &&
  “ ((Z.quot b_2 2) <= INT_MAX) ” &&
  “ ((0 : Int) <= (Z.quot b_2 2)) ”
  &&  emp
)

noncomputable def modular_mul_entail_wit_2_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (ModularMulProgress a b modulus (Z.rem (a_2 + a_2) modulus) (Z.quot b_2 2) res 1)

noncomputable def modular_mul_entail_wit_2_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.rem (a_2 + a_2) modulus) < modulus)

noncomputable def modular_mul_entail_wit_2_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (((0 : Int) - modulus) < (Z.rem (a_2 + a_2) modulus))

noncomputable def modular_mul_entail_wit_2_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((Z.quot b_2 2) <= INT_MAX)

noncomputable def modular_mul_entail_wit_2_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : ((Z.rem b_2 2) ≠ 1)) (PreH2 : (b_2 > (0 : Int))) (PreH3 : ((0 : Int) < modulus)) (PreH4 : ((modulus * 2) <= INT_MAX)) (PreH5 : ((0 : Int) <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : (((0 : Int) - modulus) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (((0 : Int) - modulus) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  ((0 : Int) <= (Z.quot b_2 2))

noncomputable def modular_mul_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = ((0 : Int) - 1))) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMul a b modulus (res * flag)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = ((0 : Int) - 1))) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMul a b modulus (res * ((0 : Int) - 1))) ”
  &&  emp
)

noncomputable def modular_mul_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = ((0 : Int) - 1))) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (ModularMul a b modulus (res * ((0 : Int) - 1)))

noncomputable def modular_mul_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMul a b modulus (res * flag)) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  TT && emp 
|--
  “ (ModularMul a b modulus (res * 1)) ”
  &&  emp
)

noncomputable def modular_mul_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) (modulus : Int) (b_2 : Int) (flag : Int) (a_2 : Int) (res : Int) ,
forall (PreH1 : (b_2 <= (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((modulus * 2) <= INT_MAX)) (PreH4 : ((0 : Int) <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : (((0 : Int) - modulus) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : (((0 : Int) - modulus) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag)) ,
  (ModularMul a b modulus (res * 1))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_modular_mul_safety_wit_1 : modular_mul_safety_wit_1 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_2 : modular_mul_safety_wit_2 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_3 : modular_mul_safety_wit_3 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_4 : modular_mul_safety_wit_4 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_5 : modular_mul_safety_wit_5 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_6 : modular_mul_safety_wit_6 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_7 : modular_mul_safety_wit_7 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_8 : modular_mul_safety_wit_8 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_9 : modular_mul_safety_wit_9 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_10 : modular_mul_safety_wit_10 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_11 : modular_mul_safety_wit_11 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_12 : modular_mul_safety_wit_12 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_13 : modular_mul_safety_wit_13 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_14 : modular_mul_safety_wit_14 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_15 : modular_mul_safety_wit_15 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_16 : modular_mul_safety_wit_16 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_17 : modular_mul_safety_wit_17 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_18 : modular_mul_safety_wit_18 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_19 : modular_mul_safety_wit_19 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_20 : modular_mul_safety_wit_20 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_21 : modular_mul_safety_wit_21 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_22 : modular_mul_safety_wit_22 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_23 : modular_mul_safety_wit_23 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_24 : modular_mul_safety_wit_24 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_25 : modular_mul_safety_wit_25 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_26 : modular_mul_safety_wit_26 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_27 : modular_mul_safety_wit_27 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_28 : modular_mul_safety_wit_28 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_29 : modular_mul_safety_wit_29 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_30 : modular_mul_safety_wit_30 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_31 : modular_mul_safety_wit_31 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_32 : modular_mul_safety_wit_32 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_33 : modular_mul_safety_wit_33 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_34 : modular_mul_safety_wit_34 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_35 : modular_mul_safety_wit_35 (programVariables := programVariables)
  proof_of_modular_mul_safety_wit_36 : modular_mul_safety_wit_36 (programVariables := programVariables)
  proof_of_modular_mul_entail_wit_1_1 : modular_mul_entail_wit_1_1 (programVariables := programVariables)
  proof_of_modular_mul_entail_wit_1_2 : modular_mul_entail_wit_1_2 (programVariables := programVariables)
  proof_of_modular_mul_entail_wit_2_1 : modular_mul_entail_wit_2_1 (programVariables := programVariables)
  proof_of_modular_mul_entail_wit_2_2 : modular_mul_entail_wit_2_2 (programVariables := programVariables)
  proof_of_modular_mul_entail_wit_2_3 : modular_mul_entail_wit_2_3 (programVariables := programVariables)
  proof_of_modular_mul_entail_wit_2_4 : modular_mul_entail_wit_2_4 (programVariables := programVariables)
  proof_of_modular_mul_return_wit_1 : modular_mul_return_wit_1 (programVariables := programVariables)
  proof_of_modular_mul_return_wit_2 : modular_mul_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_goal
