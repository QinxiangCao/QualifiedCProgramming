import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_tutorial.float_c_program
import SimpleC.EE.QCP_demos_tutorial.float_c_program_spec

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.float_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_tutorial.float_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance float_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def float_identity_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) ,
  TT && emp 
|--
  “ (x = x) ”
  &&  emp

noncomputable def float_one_from_int_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def float_one_from_int_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  “ ((Z_to_fp32 (1)) = (fp32_of_real (1.0))) ”
  &&  emp

noncomputable def int_to_float_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : (x <= 16777216)) ,
  TT && emp 
|--
  “ ((Z_to_fp32 (x)) = (Z_to_fp32 (x))) ”
  &&  emp

noncomputable def float_one_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  “ ((fp32_of_real (1.0)) = (fp32_of_real (1.0))) ”
  &&  emp

noncomputable def double_identity_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) ,
  TT && emp 
|--
  “ (x = x) ”
  &&  emp

noncomputable def float_literals_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  “ ((fp32_of_real (2E+1)) = (fp32_of_real (20.0))) ”
  &&  emp

noncomputable def double_literals_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  “ ((fp64_of_real (2E+1)) = (fp64_of_real (20.0))) ”
  &&  emp

noncomputable def float_literal_addition_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  TT && emp 

noncomputable def double_literal_addition_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  TT && emp 

noncomputable def float_add_literal_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) ,
forall (PreH1 : (fp32_isFinite x)) (PreH2 : (x < (FLT_MAX - (fp32_of_real (1.0))))) ,
  TT && emp 
|--
  “ ((fp32_add (x) ((fp32_of_real (1.0)))) = (fp32_add (x) ((fp32_of_real (1.0))))) ”
  &&  emp

noncomputable def float_add_int_literal_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) ,
forall (PreH1 : (fp32_isFinite x)) (PreH2 : (x < (FLT_MAX - (fp32_of_real (1.0))))) ,
  ((( &( "x" ) )) # Float |-> (x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def float_add_int_literal_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) ,
forall (PreH1 : (fp32_isFinite x)) (PreH2 : (x < (FLT_MAX - (fp32_of_real (1.0))))) ,
  TT && emp 
|--
  “ ((fp32_add (x) ((Z_to_fp32 (1)))) = (fp32_add (x) ((fp32_of_real (1.0))))) ”
  &&  emp

noncomputable def double_add_literal_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) ,
forall (PreH1 : (fp64_isFinite x)) (PreH2 : (x < (DBL_MAX - (fp64_of_real (1.0))))) ,
  TT && emp 
|--
  “ ((fp64_add (x) ((fp64_of_real (1.0)))) = (fp64_add (x) ((fp64_of_real (1.0))))) ”
  &&  emp

noncomputable def float_literal_arithmetic_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  “ ((fp32_div ((fp32_mul ((fp32_add ((fp32_of_real (1.0))) ((fp32_of_real (2.0))))) ((fp32_sub ((fp32_of_real (3.0))) ((fp32_of_real (4.0))))))) ((fp32_of_real (5.0)))) = (fp32_div ((fp32_mul ((fp32_add ((fp32_of_real (1.0))) ((fp32_of_real (2.0))))) ((fp32_sub ((fp32_of_real (3.0))) ((fp32_of_real (4.0))))))) ((fp32_of_real (5.0))))) ”
  &&  emp

noncomputable def double_literal_arithmetic_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  “ ((fp64_div ((fp64_mul ((fp64_add ((fp64_of_real (1.0))) ((fp64_of_real (2.0))))) ((fp64_sub ((fp64_of_real (3.0))) ((fp64_of_real (4.0))))))) ((fp64_of_real (5.0)))) = (fp64_div ((fp64_mul ((fp64_add ((fp64_of_real (1.0))) ((fp64_of_real (2.0))))) ((fp64_sub ((fp64_of_real (3.0))) ((fp64_of_real (4.0))))))) ((fp64_of_real (5.0))))) ”
  &&  emp

noncomputable def float_neg_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) ,
forall (PreH1 : (fp32_isFinite x)) ,
  TT && emp 
|--
  “ ((fp32_neg (x)) = (fp32_neg (x))) ”
  &&  emp

noncomputable def double_neg_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) ,
forall (PreH1 : (fp64_isFinite x)) ,
  TT && emp 
|--
  “ ((fp64_neg (x)) = (fp64_neg (x))) ”
  &&  emp

noncomputable def float_sub_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) (y : fp32) ,
forall (PreH1 : (fp32_isFinite x)) (PreH2 : (fp32_isFinite y)) (PreH3 : (fp32_isFinite (fp32_sub (x) (y)))) ,
  TT && emp 
|--
  “ ((fp32_sub (x) (y)) = (fp32_sub (x) (y))) ”
  &&  emp

noncomputable def double_sub_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) (y : fp64) ,
forall (PreH1 : (fp64_isFinite x)) (PreH2 : (fp64_isFinite y)) (PreH3 : (fp64_isFinite (fp64_sub (x) (y)))) ,
  TT && emp 
|--
  “ ((fp64_sub (x) (y)) = (fp64_sub (x) (y))) ”
  &&  emp

noncomputable def float_mul_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) (y : fp32) ,
forall (PreH1 : (fp32_isFinite x)) (PreH2 : (fp32_isFinite y)) (PreH3 : (fp32_isFinite (fp32_mul (x) (y)))) ,
  TT && emp 
|--
  “ ((fp32_mul (x) (y)) = (fp32_mul (x) (y))) ”
  &&  emp

noncomputable def double_mul_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) (y : fp64) ,
forall (PreH1 : (fp64_isFinite x)) (PreH2 : (fp64_isFinite y)) (PreH3 : (fp64_isFinite (fp64_mul (x) (y)))) ,
  TT && emp 
|--
  “ ((fp64_mul (x) (y)) = (fp64_mul (x) (y))) ”
  &&  emp

noncomputable def float_div_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) (y : fp32) ,
forall (PreH1 : (fp32_isFinite x)) (PreH2 : (fp32_isFinite y)) (PreH3 : (fp32_ne y (fp32_of_real (0.0)))) (PreH4 : (fp32_isFinite (fp32_div (x) (y)))) ,
  TT && emp 
|--
  “ ((fp32_div (x) (y)) = (fp32_div (x) (y))) ”
  &&  emp

noncomputable def double_div_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) (y : fp64) ,
forall (PreH1 : (fp64_isFinite x)) (PreH2 : (fp64_isFinite y)) (PreH3 : (fp64_ne y (fp64_of_real (0.0)))) (PreH4 : (fp64_isFinite (fp64_div (x) (y)))) ,
  TT && emp 
|--
  “ ((fp64_div (x) (y)) = (fp64_div (x) (y))) ”
  &&  emp

noncomputable def float_mixed_expression_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) (y : fp32) ,
forall (PreH1 : (fp32_isFinite x)) (PreH2 : (fp32_isFinite y)) (PreH3 : (fp32_isFinite (fp32_mul ((fp32_add (x) (y))) ((fp32_sub (x) (y)))))) ,
  TT && emp 
|--
  “ ((fp32_mul ((fp32_add (x) (y))) ((fp32_sub (x) (y)))) = (fp32_mul ((fp32_add (x) (y))) ((fp32_sub (x) (y))))) ”
  &&  emp

noncomputable def double_mixed_expression_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) (y : fp64) ,
forall (PreH1 : (fp64_isFinite x)) (PreH2 : (fp64_isFinite y)) (PreH3 : (fp64_isFinite (fp64_add (x) (y)))) (PreH4 : (fp64_isFinite (fp64_sub (x) (y)))) (PreH5 : (fp64_isFinite (fp64_mul ((fp64_add (x) (y))) ((fp64_sub (x) (y)))))) ,
  TT && emp 
|--
  “ ((fp64_mul ((fp64_add (x) (y))) ((fp64_sub (x) (y)))) = (fp64_mul ((fp64_add (x) (y))) ((fp64_sub (x) (y))))) ”
  &&  emp

noncomputable def float_add_sub_chain_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) (y : fp32) (z : fp32) ,
forall (PreH1 : (fp32_isFinite x)) (PreH2 : (fp32_isFinite y)) (PreH3 : (fp32_isFinite z)) (PreH4 : (fp32_isFinite (fp32_add (x) (y)))) (PreH5 : (fp32_isFinite (fp32_sub ((fp32_add (x) (y))) (z)))) ,
  TT && emp 
|--
  “ ((fp32_sub ((fp32_add (x) (y))) (z)) = (fp32_sub ((fp32_add (x) (y))) (z))) ”
  &&  emp

noncomputable def double_mul_add_chain_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) (y : fp64) (z : fp64) ,
forall (PreH1 : (fp64_isFinite x)) (PreH2 : (fp64_isFinite y)) (PreH3 : (fp64_isFinite z)) (PreH4 : (fp64_isFinite (fp64_mul (x) (y)))) (PreH5 : (fp64_isFinite (fp64_add ((fp64_mul (x) (y))) (z)))) ,
  TT && emp 
|--
  “ ((fp64_add ((fp64_mul (x) (y))) (z)) = (fp64_add ((fp64_mul (x) (y))) (z))) ”
  &&  emp

noncomputable def float_literal_mul_exact_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  “ ((fp32_mul ((fp32_of_real (1.5))) ((fp32_of_real (2.0)))) = (fp32_of_real (3.0))) ”
  &&  emp

noncomputable def double_literal_div_exact_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  “ ((fp64_div ((fp64_of_real (7.5))) ((fp64_of_real (2.5)))) = (fp64_of_real (3.0))) ”
  &&  emp

noncomputable def float_sub_self_zero_branch_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) ,
forall (PreH1 : (fp32_ne (fp32_sub (x) (x)) (fp32_of_real (0.0)))) (PreH2 : (fp32_isFinite x)) (PreH3 : (fp32_isFinite (fp32_sub (x) (x)))) ,
  ((( &( "x" ) )) # Float |-> (x))
|--
  “ False ”

noncomputable def float_sub_self_zero_branch_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) ,
forall (PreH1 : (fp32_eq (fp32_sub (x) (x)) (fp32_of_real (0.0)))) (PreH2 : (fp32_isFinite x)) (PreH3 : (fp32_isFinite (fp32_sub (x) (x)))) ,
  ((( &( "x" ) )) # Float |-> (x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def float_sub_self_zero_branch_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) ,
forall (PreH1 : (fp32_eq (fp32_sub (x) (x)) (fp32_of_real (0.0)))) (PreH2 : (fp32_isFinite x)) (PreH3 : (fp32_isFinite (fp32_sub (x) (x)))) ,
  TT && emp 
|--
  “ (1 = 1) ”
  &&  emp

noncomputable def double_div_self_one_branch_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) ,
forall (PreH1 : (fp64_ne (fp64_div (x) (x)) (fp64_of_real (1.0)))) (PreH2 : (fp64_isFinite x)) (PreH3 : (fp64_ne x (fp64_of_real (0.0)))) (PreH4 : (fp64_isFinite (fp64_div (x) (x)))) ,
  ((( &( "x" ) )) # Double |-> (x))
|--
  “ False ”

noncomputable def double_div_self_one_branch_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) ,
forall (PreH1 : (fp64_eq (fp64_div (x) (x)) (fp64_of_real (1.0)))) (PreH2 : (fp64_isFinite x)) (PreH3 : (fp64_ne x (fp64_of_real (0.0)))) (PreH4 : (fp64_isFinite (fp64_div (x) (x)))) ,
  ((( &( "x" ) )) # Double |-> (x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def double_div_self_one_branch_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) ,
forall (PreH1 : (fp64_eq (fp64_div (x) (x)) (fp64_of_real (1.0)))) (PreH2 : (fp64_isFinite x)) (PreH3 : (fp64_ne x (fp64_of_real (0.0)))) (PreH4 : (fp64_isFinite (fp64_div (x) (x)))) ,
  TT && emp 
|--
  “ (1 = 1) ”
  &&  emp

noncomputable def float_neg_involution_branch_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) ,
forall (PreH1 : (fp32_ne (fp32_neg ((fp32_neg (x)))) x)) (PreH2 : (fp32_isFinite x)) (PreH3 : (fp32_isFinite (fp32_neg (x)))) (PreH4 : (fp32_isFinite (fp32_neg ((fp32_neg (x)))))) ,
  ((( &( "x" ) )) # Float |-> (x))
|--
  “ False ”

noncomputable def float_neg_involution_branch_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) ,
forall (PreH1 : (fp32_eq (fp32_neg ((fp32_neg (x)))) x)) (PreH2 : (fp32_isFinite x)) (PreH3 : (fp32_isFinite (fp32_neg (x)))) (PreH4 : (fp32_isFinite (fp32_neg ((fp32_neg (x)))))) ,
  ((( &( "x" ) )) # Float |-> (x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def float_neg_involution_branch_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) ,
forall (PreH1 : (fp32_eq (fp32_neg ((fp32_neg (x)))) x)) (PreH2 : (fp32_isFinite x)) (PreH3 : (fp32_isFinite (fp32_neg (x)))) (PreH4 : (fp32_isFinite (fp32_neg ((fp32_neg (x)))))) ,
  TT && emp 
|--
  “ (1 = 1) ”
  &&  emp

noncomputable def float_lt_branch_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) (y : fp32) ,
forall (PreH1 : (fp32_lt x y)) (PreH2 : (fp32_isFinite x)) (PreH3 : (fp32_isFinite y)) ,
  ((( &( "x" ) )) # Float |-> (x))
  ** ((( &( "y" ) )) # Float |-> (y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def float_lt_branch_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) (y : fp32) ,
forall (PreH1 : (fp32_ge x y)) (PreH2 : (fp32_isFinite x)) (PreH3 : (fp32_isFinite y)) ,
  ((( &( "x" ) )) # Float |-> (x))
  ** ((( &( "y" ) )) # Float |-> (y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def float_lt_branch_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) (y : fp32) ,
forall (PreH1 : (fp32_ge x y)) (PreH2 : (fp32_isFinite x)) (PreH3 : (fp32_isFinite y)) ,
  TT && emp 
|--
  “ (fp32_ge x y) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  emp

noncomputable def float_lt_branch_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) (y : fp32) ,
forall (PreH1 : (fp32_lt x y)) (PreH2 : (fp32_isFinite x)) (PreH3 : (fp32_isFinite y)) ,
  TT && emp 
|--
  “ (fp32_lt x y) ” &&
  “ (1 = 1) ”
  &&  emp

noncomputable def float_ne_branch_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) (y : fp32) ,
forall (PreH1 : (fp32_ne x y)) (PreH2 : (fp32_isFinite x)) (PreH3 : (fp32_isFinite y)) ,
  ((( &( "x" ) )) # Float |-> (x))
  ** ((( &( "y" ) )) # Float |-> (y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def float_ne_branch_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) (y : fp32) ,
forall (PreH1 : (fp32_eq x y)) (PreH2 : (fp32_isFinite x)) (PreH3 : (fp32_isFinite y)) ,
  ((( &( "x" ) )) # Float |-> (x))
  ** ((( &( "y" ) )) # Float |-> (y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def float_ne_branch_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) (y : fp32) ,
forall (PreH1 : (fp32_eq x y)) (PreH2 : (fp32_isFinite x)) (PreH3 : (fp32_isFinite y)) ,
  TT && emp 
|--
  “ (fp32_eq x y) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  emp

noncomputable def float_ne_branch_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp32) (y : fp32) ,
forall (PreH1 : (fp32_ne x y)) (PreH2 : (fp32_isFinite x)) (PreH3 : (fp32_isFinite y)) ,
  TT && emp 
|--
  “ (fp32_ne x y) ” &&
  “ (1 = 1) ”
  &&  emp

noncomputable def double_eq_branch_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) (y : fp64) ,
forall (PreH1 : (fp64_eq x y)) (PreH2 : (fp64_isFinite x)) (PreH3 : (fp64_isFinite y)) ,
  ((( &( "x" ) )) # Double |-> (x))
  ** ((( &( "y" ) )) # Double |-> (y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def double_eq_branch_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) (y : fp64) ,
forall (PreH1 : (fp64_ne x y)) (PreH2 : (fp64_isFinite x)) (PreH3 : (fp64_isFinite y)) ,
  ((( &( "x" ) )) # Double |-> (x))
  ** ((( &( "y" ) )) # Double |-> (y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def double_eq_branch_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) (y : fp64) ,
forall (PreH1 : (fp64_ne x y)) (PreH2 : (fp64_isFinite x)) (PreH3 : (fp64_isFinite y)) ,
  TT && emp 
|--
  “ (fp64_ne x y) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  emp

noncomputable def double_eq_branch_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) (y : fp64) ,
forall (PreH1 : (fp64_eq x y)) (PreH2 : (fp64_isFinite x)) (PreH3 : (fp64_isFinite y)) ,
  TT && emp 
|--
  “ (fp64_eq x y) ” &&
  “ (1 = 1) ”
  &&  emp

noncomputable def double_ge_branch_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) (y : fp64) ,
forall (PreH1 : (fp64_ge x y)) (PreH2 : (fp64_isFinite x)) (PreH3 : (fp64_isFinite y)) ,
  ((( &( "x" ) )) # Double |-> (x))
  ** ((( &( "y" ) )) # Double |-> (y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def double_ge_branch_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) (y : fp64) ,
forall (PreH1 : (fp64_lt x y)) (PreH2 : (fp64_isFinite x)) (PreH3 : (fp64_isFinite y)) ,
  ((( &( "x" ) )) # Double |-> (x))
  ** ((( &( "y" ) )) # Double |-> (y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def double_ge_branch_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) (y : fp64) ,
forall (PreH1 : (fp64_lt x y)) (PreH2 : (fp64_isFinite x)) (PreH3 : (fp64_isFinite y)) ,
  TT && emp 
|--
  “ (fp64_lt x y) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  emp

noncomputable def double_ge_branch_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : fp64) (y : fp64) ,
forall (PreH1 : (fp64_ge x y)) (PreH2 : (fp64_isFinite x)) (PreH3 : (fp64_isFinite y)) ,
  TT && emp 
|--
  “ (fp64_ge x y) ” &&
  “ (1 = 1) ”
  &&  emp


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_float_identity_return_wit_1 : float_identity_return_wit_1 (programVariables := programVariables)
  proof_of_float_one_from_int_safety_wit_1 : float_one_from_int_safety_wit_1 (programVariables := programVariables)
  proof_of_float_one_from_int_return_wit_1 : float_one_from_int_return_wit_1 (programVariables := programVariables)
  proof_of_int_to_float_return_wit_1 : int_to_float_return_wit_1 (programVariables := programVariables)
  proof_of_float_one_return_wit_1 : float_one_return_wit_1 (programVariables := programVariables)
  proof_of_double_identity_return_wit_1 : double_identity_return_wit_1 (programVariables := programVariables)
  proof_of_float_literals_return_wit_1 : float_literals_return_wit_1 (programVariables := programVariables)
  proof_of_double_literals_return_wit_1 : double_literals_return_wit_1 (programVariables := programVariables)
  proof_of_float_literal_addition_return_wit_1 : float_literal_addition_return_wit_1 (programVariables := programVariables)
  proof_of_double_literal_addition_return_wit_1 : double_literal_addition_return_wit_1 (programVariables := programVariables)
  proof_of_float_add_literal_return_wit_1 : float_add_literal_return_wit_1 (programVariables := programVariables)
  proof_of_float_add_int_literal_safety_wit_1 : float_add_int_literal_safety_wit_1 (programVariables := programVariables)
  proof_of_float_add_int_literal_return_wit_1 : float_add_int_literal_return_wit_1 (programVariables := programVariables)
  proof_of_double_add_literal_return_wit_1 : double_add_literal_return_wit_1 (programVariables := programVariables)
  proof_of_float_literal_arithmetic_return_wit_1 : float_literal_arithmetic_return_wit_1 (programVariables := programVariables)
  proof_of_double_literal_arithmetic_return_wit_1 : double_literal_arithmetic_return_wit_1 (programVariables := programVariables)
  proof_of_float_neg_return_wit_1 : float_neg_return_wit_1 (programVariables := programVariables)
  proof_of_double_neg_return_wit_1 : double_neg_return_wit_1 (programVariables := programVariables)
  proof_of_float_sub_return_wit_1 : float_sub_return_wit_1 (programVariables := programVariables)
  proof_of_double_sub_return_wit_1 : double_sub_return_wit_1 (programVariables := programVariables)
  proof_of_float_mul_return_wit_1 : float_mul_return_wit_1 (programVariables := programVariables)
  proof_of_double_mul_return_wit_1 : double_mul_return_wit_1 (programVariables := programVariables)
  proof_of_float_div_return_wit_1 : float_div_return_wit_1 (programVariables := programVariables)
  proof_of_double_div_return_wit_1 : double_div_return_wit_1 (programVariables := programVariables)
  proof_of_float_mixed_expression_return_wit_1 : float_mixed_expression_return_wit_1 (programVariables := programVariables)
  proof_of_double_mixed_expression_return_wit_1 : double_mixed_expression_return_wit_1 (programVariables := programVariables)
  proof_of_float_add_sub_chain_return_wit_1 : float_add_sub_chain_return_wit_1 (programVariables := programVariables)
  proof_of_double_mul_add_chain_return_wit_1 : double_mul_add_chain_return_wit_1 (programVariables := programVariables)
  proof_of_float_literal_mul_exact_return_wit_1 : float_literal_mul_exact_return_wit_1 (programVariables := programVariables)
  proof_of_double_literal_div_exact_return_wit_1 : double_literal_div_exact_return_wit_1 (programVariables := programVariables)
  proof_of_float_sub_self_zero_branch_safety_wit_1 : float_sub_self_zero_branch_safety_wit_1 (programVariables := programVariables)
  proof_of_float_sub_self_zero_branch_safety_wit_2 : float_sub_self_zero_branch_safety_wit_2 (programVariables := programVariables)
  proof_of_float_sub_self_zero_branch_return_wit_1 : float_sub_self_zero_branch_return_wit_1 (programVariables := programVariables)
  proof_of_double_div_self_one_branch_safety_wit_1 : double_div_self_one_branch_safety_wit_1 (programVariables := programVariables)
  proof_of_double_div_self_one_branch_safety_wit_2 : double_div_self_one_branch_safety_wit_2 (programVariables := programVariables)
  proof_of_double_div_self_one_branch_return_wit_1 : double_div_self_one_branch_return_wit_1 (programVariables := programVariables)
  proof_of_float_neg_involution_branch_safety_wit_1 : float_neg_involution_branch_safety_wit_1 (programVariables := programVariables)
  proof_of_float_neg_involution_branch_safety_wit_2 : float_neg_involution_branch_safety_wit_2 (programVariables := programVariables)
  proof_of_float_neg_involution_branch_return_wit_1 : float_neg_involution_branch_return_wit_1 (programVariables := programVariables)
  proof_of_float_lt_branch_safety_wit_1 : float_lt_branch_safety_wit_1 (programVariables := programVariables)
  proof_of_float_lt_branch_safety_wit_2 : float_lt_branch_safety_wit_2 (programVariables := programVariables)
  proof_of_float_lt_branch_return_wit_1 : float_lt_branch_return_wit_1 (programVariables := programVariables)
  proof_of_float_lt_branch_return_wit_2 : float_lt_branch_return_wit_2 (programVariables := programVariables)
  proof_of_float_ne_branch_safety_wit_1 : float_ne_branch_safety_wit_1 (programVariables := programVariables)
  proof_of_float_ne_branch_safety_wit_2 : float_ne_branch_safety_wit_2 (programVariables := programVariables)
  proof_of_float_ne_branch_return_wit_1 : float_ne_branch_return_wit_1 (programVariables := programVariables)
  proof_of_float_ne_branch_return_wit_2 : float_ne_branch_return_wit_2 (programVariables := programVariables)
  proof_of_double_eq_branch_safety_wit_1 : double_eq_branch_safety_wit_1 (programVariables := programVariables)
  proof_of_double_eq_branch_safety_wit_2 : double_eq_branch_safety_wit_2 (programVariables := programVariables)
  proof_of_double_eq_branch_return_wit_1 : double_eq_branch_return_wit_1 (programVariables := programVariables)
  proof_of_double_eq_branch_return_wit_2 : double_eq_branch_return_wit_2 (programVariables := programVariables)
  proof_of_double_ge_branch_safety_wit_1 : double_ge_branch_safety_wit_1 (programVariables := programVariables)
  proof_of_double_ge_branch_safety_wit_2 : double_ge_branch_safety_wit_2 (programVariables := programVariables)
  proof_of_double_ge_branch_return_wit_1 : double_ge_branch_return_wit_1 (programVariables := programVariables)
  proof_of_double_ge_branch_return_wit_2 : double_ge_branch_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_tutorial.float_goal
