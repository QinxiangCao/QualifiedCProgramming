import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program
import SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program_spec
import SimpleC.EE.test_code_verify.gmp_def_h_program
import SimpleC.EE.test_code_verify.gmp_model
import AUXLib.Prime

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program
open SimpleC.EE.test_code_verify.gmp_def_h_program
open SimpleC.EE.test_code_verify.gmp_model
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance create_inverse_coefficients_gmp_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def create_inverse_coefficients_gmp_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (zf < (0 : Int))) (PreH2 : (retval_3 = (-1))) (PreH3 : (mod_inverse_spec zp zs inv)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (scale ≠ (0 : Int))) (PreH7 : (factor ≠ (0 : Int))) (PreH8 : (p ≠ (0 : Int))) (PreH9 : (inverse_scale ≠ (0 : Int))) (PreH10 : (inverse_factor ≠ (0 : Int))) (PreH11 : (inverse_scale ≠ inverse_factor)) (PreH12 : ( AUXLib.Prime.prime  zp)) (PreH13 : ((0 : Int) < zs)) (PreH14 : (zs < zp)) (PreH15 : ((0 : Int) <= zf)) (PreH16 : (zf < zp)) ,
  (store_Z factor zf)
  ** (store_Z retval inv)
  ** (store_Z scale zs)
  ** (store_Z p zp)
  ** (store_Z retval_2 (0 : Int))
  ** ((( &( "factor_result" ) )) # Ptr |-> (retval_2))
  ** ((( &( "scale_result" ) )) # Ptr |-> (retval))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor))
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)
|--
  “ False ”

noncomputable def create_inverse_coefficients_gmp_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (zf = (0 : Int))) (PreH2 : (retval_3 = (0 : Int))) (PreH3 : (mod_inverse_spec zp zs inv)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (scale ≠ (0 : Int))) (PreH7 : (factor ≠ (0 : Int))) (PreH8 : (p ≠ (0 : Int))) (PreH9 : (inverse_scale ≠ (0 : Int))) (PreH10 : (inverse_factor ≠ (0 : Int))) (PreH11 : (inverse_scale ≠ inverse_factor)) (PreH12 : ( AUXLib.Prime.prime  zp)) (PreH13 : ((0 : Int) < zs)) (PreH14 : (zs < zp)) (PreH15 : ((0 : Int) <= zf)) (PreH16 : (zf < zp)) ,
  (store_Z factor zf)
  ** (store_Z retval inv)
  ** (store_Z scale zs)
  ** (store_Z p zp)
  ** (store_Z retval_2 (0 : Int))
  ** ((( &( "factor_result" ) )) # Ptr |-> (retval_2))
  ** ((( &( "scale_result" ) )) # Ptr |-> (retval))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor))
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def create_inverse_coefficients_gmp_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (zf > (0 : Int))) (PreH2 : (retval_3 = 1)) (PreH3 : (mod_inverse_spec zp zs inv)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (scale ≠ (0 : Int))) (PreH7 : (factor ≠ (0 : Int))) (PreH8 : (p ≠ (0 : Int))) (PreH9 : (inverse_scale ≠ (0 : Int))) (PreH10 : (inverse_factor ≠ (0 : Int))) (PreH11 : (inverse_scale ≠ inverse_factor)) (PreH12 : ( AUXLib.Prime.prime  zp)) (PreH13 : ((0 : Int) < zs)) (PreH14 : (zs < zp)) (PreH15 : ((0 : Int) <= zf)) (PreH16 : (zf < zp)) ,
  (store_Z factor zf)
  ** (store_Z retval inv)
  ** (store_Z scale zs)
  ** (store_Z p zp)
  ** (store_Z retval_2 (0 : Int))
  ** ((( &( "factor_result" ) )) # Ptr |-> (retval_2))
  ** ((( &( "scale_result" ) )) # Ptr |-> (retval))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor))
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def create_inverse_coefficients_gmp_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (zf = (0 : Int))) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  (store_Z factor zf)
  ** (store_Z retval inv)
  ** (store_Z scale zs)
  ** (store_Z p zp)
  ** (store_Z retval_2 (0 : Int))
  ** ((( &( "factor_result" ) )) # Ptr |-> (retval_2))
  ** ((( &( "scale_result" ) )) # Ptr |-> (retval))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor))
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)
|--
  “ False ”

noncomputable def create_inverse_coefficients_gmp_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (zf > (0 : Int))) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  (store_Z factor zf)
  ** (store_Z retval inv)
  ** (store_Z scale zs)
  ** (store_Z p zp)
  ** (store_Z retval_2 (0 : Int))
  ** ((( &( "factor_result" ) )) # Ptr |-> (retval_2))
  ** ((( &( "scale_result" ) )) # Ptr |-> (retval))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor))
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)
|--
  “ False ”

noncomputable def create_inverse_coefficients_gmp_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (zf > (0 : Int))) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  (store_Z retval_2 (zp - zf))
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** (store_Z retval inv)
  ** (store_Z scale zs)
  ** ((inverse_scale) # Ptr |-> (retval))
  ** ((inverse_factor) # Ptr |-> (retval_2))
|--
  EX si : Int, EX fi : Int, EX zi : Int, EX zback : Int,
  “ (si ≠ (0 : Int)) ” &&
  “ (fi ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec zp zs zi) ” &&
  “ ((0 : Int) <= zi) ” &&
  “ (zi < zp) ” &&
  “ ((0 : Int) <= zback) ” &&
  “ (zback < zp) ” &&
  “ ((Z.rem (zf + zback) zp) = (0 : Int)) ” &&
  “ ((zf = (0 : Int)) -> (zback = (0 : Int))) ” &&
  “ ((zf ≠ (0 : Int)) -> (zback = (zp - zf))) ”
  &&  (store_Z scale zs)
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** ((inverse_scale) # Ptr |-> (si))
  ** ((inverse_factor) # Ptr |-> (fi))
  ** (store_Z si zi)
  ** (store_Z fi zback)
) ∨
(
forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (zf > (0 : Int))) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  TT && emp 
|--
  “ ((Z.rem (zf + (zp - zf)) zp) = (0 : Int)) ” &&
  “ (inv < zp) ” &&
  “ ((0 : Int) <= inv) ”
  &&  emp
)

noncomputable def create_inverse_coefficients_gmp_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (zf > (0 : Int))) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  ((Z.rem (zf + (zp - zf)) zp) = (0 : Int))

noncomputable def create_inverse_coefficients_gmp_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (zf > (0 : Int))) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  (inv < zp)

noncomputable def create_inverse_coefficients_gmp_return_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (zf > (0 : Int))) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  ((0 : Int) <= inv)

noncomputable def create_inverse_coefficients_gmp_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (zf = (0 : Int))) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  (store_Z factor zf)
  ** (store_Z retval inv)
  ** (store_Z scale zs)
  ** (store_Z p zp)
  ** (store_Z retval_2 (0 : Int))
  ** ((inverse_scale) # Ptr |-> (retval))
  ** ((inverse_factor) # Ptr |-> (retval_2))
|--
  EX si : Int, EX fi : Int, EX zi : Int, EX zback : Int,
  “ (si ≠ (0 : Int)) ” &&
  “ (fi ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec zp zs zi) ” &&
  “ ((0 : Int) <= zi) ” &&
  “ (zi < zp) ” &&
  “ ((0 : Int) <= zback) ” &&
  “ (zback < zp) ” &&
  “ ((Z.rem (zf + zback) zp) = (0 : Int)) ” &&
  “ ((zf = (0 : Int)) -> (zback = (0 : Int))) ” &&
  “ ((zf ≠ (0 : Int)) -> (zback = (zp - zf))) ”
  &&  (store_Z scale zs)
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** ((inverse_scale) # Ptr |-> (si))
  ** ((inverse_factor) # Ptr |-> (fi))
  ** (store_Z si zi)
  ** (store_Z fi zback)
) ∨
(
forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (zf = (0 : Int))) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  TT && emp 
|--
  “ ((Z.rem ((0 : Int) + (0 : Int)) zp) = (0 : Int)) ” &&
  “ (inv < zp) ” &&
  “ ((0 : Int) <= inv) ”
  &&  emp
)

noncomputable def create_inverse_coefficients_gmp_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (zf = (0 : Int))) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  ((Z.rem ((0 : Int) + (0 : Int)) zp) = (0 : Int))

noncomputable def create_inverse_coefficients_gmp_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (zf = (0 : Int))) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  (inv < zp)

noncomputable def create_inverse_coefficients_gmp_return_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (zf = (0 : Int))) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  ((0 : Int) <= inv)

noncomputable def create_inverse_coefficients_gmp_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) ,
forall (PreH1 : (scale ≠ (0 : Int))) (PreH2 : (factor ≠ (0 : Int))) (PreH3 : (p ≠ (0 : Int))) (PreH4 : (inverse_scale ≠ (0 : Int))) (PreH5 : (inverse_factor ≠ (0 : Int))) (PreH6 : (inverse_scale ≠ inverse_factor)) (PreH7 : ( AUXLib.Prime.prime  zp)) (PreH8 : ((0 : Int) < zs)) (PreH9 : (zs < zp)) (PreH10 : ((0 : Int) <= zf)) (PreH11 : (zf < zp)) ,
  (store_Z scale zs)
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)
|--
  “ (scale ≠ (0 : Int)) ” &&
  “ (factor ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ (0 : Int)) ” &&
  “ (inverse_factor ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ inverse_factor) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) < zs) ” &&
  “ (zs < zp) ” &&
  “ ((0 : Int) <= zf) ” &&
  “ (zf < zp) ”
  &&  (store_Z scale zs)
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)

noncomputable def create_inverse_coefficients_gmp_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (scale ≠ (0 : Int))) (PreH3 : (factor ≠ (0 : Int))) (PreH4 : (p ≠ (0 : Int))) (PreH5 : (inverse_scale ≠ (0 : Int))) (PreH6 : (inverse_factor ≠ (0 : Int))) (PreH7 : (inverse_scale ≠ inverse_factor)) (PreH8 : ( AUXLib.Prime.prime  zp)) (PreH9 : ((0 : Int) < zs)) (PreH10 : (zs < zp)) (PreH11 : ((0 : Int) <= zf)) (PreH12 : (zf < zp)) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z scale zs)
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (scale ≠ (0 : Int)) ” &&
  “ (factor ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ (0 : Int)) ” &&
  “ (inverse_factor ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ inverse_factor) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) < zs) ” &&
  “ (zs < zp) ” &&
  “ ((0 : Int) <= zf) ” &&
  “ (zf < zp) ”
  &&  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z scale zs)
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)

noncomputable def create_inverse_coefficients_gmp_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (scale ≠ (0 : Int))) (PreH4 : (factor ≠ (0 : Int))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (inverse_scale ≠ (0 : Int))) (PreH7 : (inverse_factor ≠ (0 : Int))) (PreH8 : (inverse_scale ≠ inverse_factor)) (PreH9 : ( AUXLib.Prime.prime  zp)) (PreH10 : ((0 : Int) < zs)) (PreH11 : (zs < zp)) (PreH12 : ((0 : Int) <= zf)) (PreH13 : (zf < zp)) ,
  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z scale zs)
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)
|--
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (scale ≠ (0 : Int)) ” &&
  “ (factor ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ (0 : Int)) ” &&
  “ (inverse_factor ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ inverse_factor) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) < zs) ” &&
  “ (zs < zp) ” &&
  “ ((0 : Int) <= zf) ” &&
  “ (zf < zp) ”
  &&  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z scale zs)
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)

noncomputable def create_inverse_coefficients_gmp_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (scale ≠ (0 : Int))) (PreH4 : (factor ≠ (0 : Int))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (inverse_scale ≠ (0 : Int))) (PreH7 : (inverse_factor ≠ (0 : Int))) (PreH8 : (inverse_scale ≠ inverse_factor)) (PreH9 : ( AUXLib.Prime.prime  zp)) (PreH10 : ((0 : Int) < zs)) (PreH11 : (zs < zp)) (PreH12 : ((0 : Int) <= zf)) (PreH13 : (zf < zp)) ,
  (store_Z retval (0 : Int))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z scale zs)
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)
|--
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (scale ≠ (0 : Int)) ” &&
  “ (factor ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ (0 : Int)) ” &&
  “ (inverse_factor ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ inverse_factor) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) < zs) ” &&
  “ (zs < zp) ” &&
  “ ((0 : Int) <= zf) ” &&
  “ (zf < zp) ”
  &&  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z retval (0 : Int))
  ** (store_Z scale zs)
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)

noncomputable def create_inverse_coefficients_gmp_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (scale ≠ (0 : Int))) (PreH4 : (factor ≠ (0 : Int))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (inverse_scale ≠ (0 : Int))) (PreH7 : (inverse_factor ≠ (0 : Int))) (PreH8 : (inverse_scale ≠ inverse_factor)) (PreH9 : ( AUXLib.Prime.prime  zp)) (PreH10 : ((0 : Int) < zs)) (PreH11 : (zs < zp)) (PreH12 : ((0 : Int) <= zf)) (PreH13 : (zf < zp)) ,
  (store_Z retval_2 (0 : Int))
  ** (store_Z retval (0 : Int))
  ** (store_Z scale zs)
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (scale ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) < zs) ” &&
  “ (zs < zp) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (scale ≠ (0 : Int)) ” &&
  “ (factor ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ (0 : Int)) ” &&
  “ (inverse_factor ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ inverse_factor) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) < zs) ” &&
  “ (zs < zp) ” &&
  “ ((0 : Int) <= zf) ” &&
  “ (zf < zp) ”
  &&  (store_Z retval (0 : Int))
  ** (store_Z scale zs)
  ** (store_Z p zp)
  ** (store_Z retval_2 (0 : Int))
  ** (store_Z factor zf)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)

noncomputable def create_inverse_coefficients_gmp_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) ,
forall (PreH1 : (mod_inverse_spec zp zs inv)) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (scale ≠ (0 : Int))) (PreH5 : (factor ≠ (0 : Int))) (PreH6 : (p ≠ (0 : Int))) (PreH7 : (inverse_scale ≠ (0 : Int))) (PreH8 : (inverse_factor ≠ (0 : Int))) (PreH9 : (inverse_scale ≠ inverse_factor)) (PreH10 : ( AUXLib.Prime.prime  zp)) (PreH11 : ((0 : Int) < zs)) (PreH12 : (zs < zp)) (PreH13 : ((0 : Int) <= zf)) (PreH14 : (zf < zp)) ,
  (store_Z retval inv)
  ** (store_Z scale zs)
  ** (store_Z p zp)
  ** (store_Z retval_2 (0 : Int))
  ** (store_Z factor zf)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)
|--
  “ (mod_inverse_spec zp zs inv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (scale ≠ (0 : Int)) ” &&
  “ (factor ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ (0 : Int)) ” &&
  “ (inverse_factor ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ inverse_factor) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) < zs) ” &&
  “ (zs < zp) ” &&
  “ ((0 : Int) <= zf) ” &&
  “ (zf < zp) ”
  &&  (store_Z factor zf)
  ** (store_Z retval inv)
  ** (store_Z scale zs)
  ** (store_Z p zp)
  ** (store_Z retval_2 (0 : Int))
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)

noncomputable def create_inverse_coefficients_gmp_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (zf > (0 : Int))) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  (store_Z factor zf)
  ** (store_Z retval inv)
  ** (store_Z scale zs)
  ** (store_Z p zp)
  ** (store_Z retval_2 (0 : Int))
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)
|--
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (zf > (0 : Int)) ” &&
  “ (retval_3 = 1) ” &&
  “ (mod_inverse_spec zp zs inv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (scale ≠ (0 : Int)) ” &&
  “ (factor ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ (0 : Int)) ” &&
  “ (inverse_factor ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ inverse_factor) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) < zs) ” &&
  “ (zs < zp) ” &&
  “ ((0 : Int) <= zf) ” &&
  “ (zf < zp) ”
  &&  (store_Z retval_2 (0 : Int))
  ** (store_Z p zp)
  ** (store_Z factor zf)
  ** (store_Z retval inv)
  ** (store_Z scale zs)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)

noncomputable def create_inverse_coefficients_gmp_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (zs : Int) (zf : Int) (zp : Int) (scale : Int) (factor : Int) (p : Int) (inverse_scale : Int) (inverse_factor : Int) (retval : Int) (retval_2 : Int) (inv : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (zf > (0 : Int))) (PreH3 : (retval_3 = 1)) (PreH4 : (mod_inverse_spec zp zs inv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (scale ≠ (0 : Int))) (PreH8 : (factor ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (inverse_scale ≠ (0 : Int))) (PreH11 : (inverse_factor ≠ (0 : Int))) (PreH12 : (inverse_scale ≠ inverse_factor)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) < zs)) (PreH15 : (zs < zp)) (PreH16 : ((0 : Int) <= zf)) (PreH17 : (zf < zp)) ,
  (store_Z retval_2 zp)
  ** (store_Z p zp)
  ** (store_Z factor zf)
  ** (store_Z retval inv)
  ** (store_Z scale zs)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)
|--
  “ (retval_2 = retval_2) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (zf > (0 : Int)) ” &&
  “ (retval_3 = 1) ” &&
  “ (mod_inverse_spec zp zs inv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (scale ≠ (0 : Int)) ” &&
  “ (factor ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ (0 : Int)) ” &&
  “ (inverse_factor ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ inverse_factor) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) < zs) ” &&
  “ (zs < zp) ” &&
  “ ((0 : Int) <= zf) ” &&
  “ (zf < zp) ”
  &&  (store_Z retval_2 zp)
  ** (store_Z factor zf)
  ** (store_Z p zp)
  ** (store_Z retval inv)
  ** (store_Z scale zs)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_create_inverse_coefficients_gmp_safety_wit_1 : create_inverse_coefficients_gmp_safety_wit_1 (programVariables := programVariables)
  proof_of_create_inverse_coefficients_gmp_safety_wit_2 : create_inverse_coefficients_gmp_safety_wit_2 (programVariables := programVariables)
  proof_of_create_inverse_coefficients_gmp_safety_wit_3 : create_inverse_coefficients_gmp_safety_wit_3 (programVariables := programVariables)
  proof_of_create_inverse_coefficients_gmp_safety_wit_4 : create_inverse_coefficients_gmp_safety_wit_4 (programVariables := programVariables)
  proof_of_create_inverse_coefficients_gmp_safety_wit_5 : create_inverse_coefficients_gmp_safety_wit_5 (programVariables := programVariables)
  proof_of_create_inverse_coefficients_gmp_partial_solve_wit_1 : create_inverse_coefficients_gmp_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_create_inverse_coefficients_gmp_partial_solve_wit_2 : create_inverse_coefficients_gmp_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_create_inverse_coefficients_gmp_partial_solve_wit_3 : create_inverse_coefficients_gmp_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_create_inverse_coefficients_gmp_partial_solve_wit_4 : create_inverse_coefficients_gmp_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_create_inverse_coefficients_gmp_partial_solve_wit_5 : create_inverse_coefficients_gmp_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_create_inverse_coefficients_gmp_partial_solve_wit_6 : create_inverse_coefficients_gmp_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_create_inverse_coefficients_gmp_partial_solve_wit_7 : create_inverse_coefficients_gmp_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_create_inverse_coefficients_gmp_partial_solve_wit_8 : create_inverse_coefficients_gmp_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_create_inverse_coefficients_gmp_return_wit_1 : create_inverse_coefficients_gmp_return_wit_1 (programVariables := programVariables)
  proof_of_create_inverse_coefficients_gmp_return_wit_2 : create_inverse_coefficients_gmp_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_goal
