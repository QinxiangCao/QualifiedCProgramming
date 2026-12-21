import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program
import SimpleC.EE.test_code_verify.gmp_def_h_program
import SimpleC.EE.test_code_verify.gmp_model
import AUXLib.Prime

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program_spec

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

local instance create_inverse_coefficients_gmp_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.mpz_sub.r_eq_a [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL za : Int,
ALL zb : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun ((result, (a, b)) : Int × Int × Int) =>
  (“ (result = a) ”
  &&  (store_Z a za)
  ** (store_Z b zb)))
(fun ((result, (a, b)) : Int × Int × Int) (_ : Unit) =>
  ((store_Z a (za - zb))
  ** (store_Z b zb))) F)

noncomputable def FnPtrSpec.mpz_sub.r_eq_a [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_sub" ) ) (Specs.mpz_sub.r_eq_a (programVariables := programVariables))

noncomputable def Specs.mpz_set.neq [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL old : Int,
ALL z : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun ((result, value) : Int × Int) =>
  ((store_Z result old)
  ** (store_Z value z)))
(fun ((result, value) : Int × Int) (_ : Unit) =>
  ((store_Z result z)
  ** (store_Z value z))) F)

noncomputable def FnPtrSpec.mpz_set.neq [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_set" ) ) (Specs.mpz_set.neq (programVariables := programVariables))

noncomputable def Specs.mpz_sgn.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL z : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic (CT_int Signed I32)))
(fun (x : Int) =>
  ((store_Z x z)))
(fun (x : Int) (retval : Int) =>
  ((“ (z < (0 : Int)) ” &&
  “ (retval = (-1)) ”
  &&  (store_Z x z))
  ||
  (“ (z = (0 : Int)) ” &&
  “ (retval = (0 : Int)) ”
  &&  (store_Z x z))
  ||
  (“ (z > (0 : Int)) ” &&
  “ (retval = 1) ”
  &&  (store_Z x z)))) F)

noncomputable def FnPtrSpec.mpz_sgn.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_sgn" ) ) (Specs.mpz_sgn.default (programVariables := programVariables))

noncomputable def Specs.mod_inv_gmp.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL old : Int,
ALL za : Int,
ALL zp : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun ((result, (value, p)) : Int × Int × Int) =>
  (“ (result ≠ (0 : Int)) ” &&
  “ (value ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) < za) ” &&
  “ (za < zp) ”
  &&  (store_Z result old)
  ** (store_Z value za)
  ** (store_Z p zp)))
(fun ((result, (value, p)) : Int × Int × Int) (_ : Unit) =>
  (EX inv : Int,
  “ (mod_inverse_spec zp za inv) ”
  &&  (store_Z result inv)
  ** (store_Z value za)
  ** (store_Z p zp))) F)

noncomputable def FnPtrSpec.mod_inv_gmp.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mod_inv_gmp" ) ) (Specs.mod_inv_gmp.low_level_spec (programVariables := programVariables))

noncomputable def Specs.mpz_init.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun (x : Int) =>
  (((&(((x) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((x) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((x) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)))
(fun (x : Int) (_ : Unit) =>
  ((store_Z x (0 : Int)))) F)

noncomputable def FnPtrSpec.mpz_init.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_init" ) ) (Specs.mpz_init.default (programVariables := programVariables))

noncomputable def Specs.malloc_mpz_struct.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))) :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_))) F)

noncomputable def FnPtrSpec.malloc_mpz_struct.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc_mpz_struct" ) ) (Specs.malloc_mpz_struct.default (programVariables := programVariables))

noncomputable def Specs.create_inverse_coefficients_gmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))), (CT_pointer (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL zs : Int,
ALL zf : Int,
ALL zp : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))), (CT_pointer (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)))], (CT_basic CT_void))
(fun ((scale, (factor, (p, (inverse_scale, inverse_factor)))) : Int × Int × Int × Int × Int) =>
  (“ (scale ≠ (0 : Int)) ” &&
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
  ** ((inverse_factor) # Ptr |->_)))
(fun ((scale, (factor, (p, (inverse_scale, inverse_factor)))) : Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX si : Int, EX fi : Int, EX zi : Int, EX zback : Int,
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
  ** (store_Z fi zback))) F)

noncomputable def FnPtrSpec.create_inverse_coefficients_gmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "create_inverse_coefficients_gmp" ) ) (Specs.create_inverse_coefficients_gmp.default (programVariables := programVariables))

end SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_c_program_spec
