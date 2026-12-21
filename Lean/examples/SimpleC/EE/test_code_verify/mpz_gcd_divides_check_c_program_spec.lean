import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program
import SimpleC.EE.test_code_verify.gmp_def_h_program
import SimpleC.EE.test_code_verify.gmp_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program
open SimpleC.EE.test_code_verify.gmp_def_h_program
open SimpleC.EE.test_code_verify.gmp_model
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance mpz_gcd_divides_check_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.mpz_gcd_divides_check.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL A : Int,
ALL B : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic (CT_int Signed I32)))
(fun ((a, b) : Int × Int) =>
  ((store_Z a A)
  ** (store_Z b B)))
(fun ((a, b) : Int × Int) (retval : Int) =>
  (“ (retval = 1) ” &&
  “ (Z.divide (Zgcd (A) (B)) A) ” &&
  “ (Z.divide (Zgcd (A) (B)) B) ”
  &&  (store_Z a A)
  ** (store_Z b B))) F)

noncomputable def FnPtrSpec.mpz_gcd_divides_check.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_gcd_divides_check" ) ) (Specs.mpz_gcd_divides_check.default (programVariables := programVariables))

noncomputable def Specs.mpz_tdiv_r.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL zn : Int,
ALL zd : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun ((r, (n, d)) : Int × Int × Int) =>
  (“ (r = n) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (zd ≠ (0 : Int)) ”
  &&  (store_Z n zn)
  ** (store_Z d zd)))
(fun ((r, (n, d)) : Int × Int × Int) (_ : Unit) =>
  ((EX qv : Int, EX rv : Int,
  “ (r = n) ” &&
  “ (zd ≠ (0 : Int)) ” &&
  “ (zn = ((qv * zd) + rv)) ” &&
  “ ((Zabs (rv)) < (Zabs (zd))) ” &&
  “ (rv = (0 : Int)) ”
  &&  (store_Z n rv)
  ** (store_Z d zd))
  ||
  (EX qv_2 : Int, EX rv_2 : Int,
  “ (r = n) ” &&
  “ (zd ≠ (0 : Int)) ” &&
  “ (zn = ((qv_2 * zd) + rv_2)) ” &&
  “ ((Zabs (rv_2)) < (Zabs (zd))) ” &&
  “ (same_sign rv_2 zn) ”
  &&  (store_Z n rv_2)
  ** (store_Z d zd)))) F)

noncomputable def FnPtrSpec.mpz_tdiv_r.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_tdiv_r" ) ) (Specs.mpz_tdiv_r.default (programVariables := programVariables))

noncomputable def Specs.mpz_gcd.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL old : Int,
ALL zu : Int,
ALL zv : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun ((g, (u, v)) : Int × Int × Int) =>
  ((store_Z g old)
  ** (store_Z u zu)
  ** (store_Z v zv)))
(fun ((g, (u, v)) : Int × Int × Int) (_ : Unit) =>
  ((store_Z g (Zgcd (zu) (zv)))
  ** (store_Z u zu)
  ** (store_Z v zv))) F)

noncomputable def FnPtrSpec.mpz_gcd.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_gcd" ) ) (Specs.mpz_gcd.default (programVariables := programVariables))

noncomputable def Specs.mpz_set.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL old : Int,
ALL z : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun ((rop, op) : Int × Int) =>
  ((store_Z rop old)
  ** (store_Z op z)))
(fun ((rop, op) : Int × Int) (_ : Unit) =>
  ((store_Z rop z)
  ** (store_Z op z))) F)

noncomputable def FnPtrSpec.mpz_set.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_set" ) ) (Specs.mpz_set.default (programVariables := programVariables))

noncomputable def Specs.mpz_clear.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL n : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun (r : Int) =>
  ((store_Z r n)))
(fun (r : Int) (_ : Unit) =>
  (EX size : Int, EX cap : Int, EX ptr : Int,
  ((&(((r) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((r) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((r) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr)))) F)

noncomputable def FnPtrSpec.mpz_clear.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_clear" ) ) (Specs.mpz_clear.default (programVariables := programVariables))

noncomputable def Specs.mpz_init.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun (x : Int) =>
  (((&(((x) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((x) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((x) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)))
(fun (x : Int) (_ : Unit) =>
  ((store_Z x (0 : Int)))) F)

noncomputable def FnPtrSpec.mpz_init.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_init" ) ) (Specs.mpz_init.default (programVariables := programVariables))

noncomputable def Specs.free_mpz_struct.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL size : Int,
ALL cap : Int,
ALL ptr : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun (x : Int) =>
  (((&(((x) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((x) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((x) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))))
(fun (x : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free_mpz_struct.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free_mpz_struct" ) ) (Specs.free_mpz_struct.default (programVariables := programVariables))

noncomputable def Specs.malloc_mpz_struct.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))) :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc_mpz_struct" ) ) (Specs.malloc_mpz_struct.default (programVariables := programVariables))

end SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program_spec
