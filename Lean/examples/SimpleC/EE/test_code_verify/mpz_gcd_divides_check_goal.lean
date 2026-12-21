import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program
import SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program_spec
import SimpleC.EE.test_code_verify.gmp_def_h_program
import SimpleC.EE.test_code_verify.gmp_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.mpz_gcd_divides_check_goal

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

local instance mpz_gcd_divides_check_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def mpz_gcd_divides_check_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (ptr : Int) (size : Int) (cap : Int) ,
forall (PreH1 : (same_sign (Zgcd (A) (B)) size)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (retval_3 ≠ (0 : Int))) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** (uintArray.undef_seg ptr (Zabs (size)) cap)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** (store_Z retval_2 A)
  ** (store_Z retval_3 B)
  ** (store_Z b B)
  ** (store_Z a A)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "rb" ) )) # Ptr |-> (retval_3))
  ** ((( &( "ra" ) )) # Ptr |-> (retval_2))
  ** ((( &( "c" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra : Int) (ra__mp_size : Int) (rb : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : ((0 : Int) <= ca)) (PreH2 : ((0 : Int) <= cb)) (PreH3 : (ra__mp_size = (0 : Int))) (PreH4 : (rb__mp_size = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "ra" ) )) # Ptr |-> (ra))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((( &( "rb" ) )) # Ptr |-> (rb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** ((( &( "ok" ) )) # Int |->_)
  ** (store_Z a A)
  ** (store_Z b B)
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra : Int) (ra__mp_size : Int) (rb : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (ra__mp_size ≠ (0 : Int))) (PreH2 : ((0 : Int) <= ca)) (PreH3 : ((0 : Int) <= cb)) (PreH4 : (ra__mp_size = (0 : Int))) (PreH5 : (rb__mp_size = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "ra" ) )) # Ptr |-> (ra))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((( &( "rb" ) )) # Ptr |-> (rb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** ((( &( "ok" ) )) # Int |->_)
  ** (store_Z a A)
  ** (store_Z b B)
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ False ”

noncomputable def mpz_gcd_divides_check_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra : Int) (ra__mp_size : Int) (rb : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (ra__mp_size = (0 : Int))) (PreH2 : ((0 : Int) <= ca)) (PreH3 : ((0 : Int) <= cb)) (PreH4 : (ra__mp_size = (0 : Int))) (PreH5 : (rb__mp_size = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "ra" ) )) # Ptr |-> (ra))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((( &( "rb" ) )) # Ptr |-> (rb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** ((( &( "ok" ) )) # Int |->_)
  ** (store_Z a A)
  ** (store_Z b B)
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra : Int) (ra__mp_size : Int) (rb : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size ≠ (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "ra" ) )) # Ptr |-> (ra))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((( &( "rb" ) )) # Ptr |-> (rb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** ((( &( "ok" ) )) # Int |->_)
  ** (store_Z a A)
  ** (store_Z b B)
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ False ”

noncomputable def mpz_gcd_divides_check_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra : Int) (ra__mp_size : Int) (rb : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : ((0 : Int) <= ca)) (PreH2 : ((0 : Int) <= cb)) (PreH3 : (ra__mp_size = (0 : Int))) (PreH4 : (rb__mp_size = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "ra" ) )) # Ptr |-> (ra))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((( &( "rb" ) )) # Ptr |-> (rb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** ((( &( "ok" ) )) # Int |->_)
  ** (store_Z a A)
  ** (store_Z b B)
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra : Int) (ra__mp_size : Int) (rb : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (ra__mp_size ≠ (0 : Int))) (PreH2 : ((0 : Int) <= ca)) (PreH3 : ((0 : Int) <= cb)) (PreH4 : (ra__mp_size = (0 : Int))) (PreH5 : (rb__mp_size = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "ra" ) )) # Ptr |-> (ra))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((( &( "rb" ) )) # Ptr |-> (rb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** ((( &( "ok" ) )) # Int |->_)
  ** (store_Z a A)
  ** (store_Z b B)
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ False ”

noncomputable def mpz_gcd_divides_check_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra : Int) (ra__mp_size : Int) (rb : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (ra__mp_size = (0 : Int))) (PreH2 : ((0 : Int) <= ca)) (PreH3 : ((0 : Int) <= cb)) (PreH4 : (ra__mp_size = (0 : Int))) (PreH5 : (rb__mp_size = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "ra" ) )) # Ptr |-> (ra))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((( &( "rb" ) )) # Ptr |-> (rb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** ((( &( "ok" ) )) # Int |->_)
  ** (store_Z a A)
  ** (store_Z b B)
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra : Int) (ra__mp_size : Int) (rb : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size ≠ (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "ra" ) )) # Ptr |-> (ra))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((( &( "rb" ) )) # Ptr |-> (rb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** ((( &( "ok" ) )) # Int |->_)
  ** (store_Z a A)
  ** (store_Z b B)
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ False ”

noncomputable def mpz_gcd_divides_check_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (ptr : Int) (size : Int) (cap : Int) ,
forall (PreH1 : (size = (0 : Int))) (PreH2 : (same_sign (Zgcd (A) (B)) size)) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_3 ≠ (0 : Int))) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** (uintArray.undef_seg ptr (Zabs (size)) cap)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** (store_Z retval_2 A)
  ** (store_Z retval_3 B)
  ** (store_Z b B)
  ** (store_Z a A)
|--
  EX pa : Int, EX pb : Int, EX ca : Int, EX cb : Int, EX ra__mp_size : Int, EX rb__mp_size : Int,
  “ ((0 : Int) <= ca) ” &&
  “ ((0 : Int) <= cb) ” &&
  “ (ra__mp_size = (0 : Int)) ” &&
  “ (rb__mp_size = (0 : Int)) ”
  &&  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
) ∨
(
forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (ptr : Int) (size : Int) (cap : Int) (ptr_2 : Int) (size_2 : Int) (cap_2 : Int) (ptr_3 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign B size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign A size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (size = (0 : Int))) (PreH6 : (same_sign (Zgcd (A) (B)) size)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 ≠ (0 : Int))) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_3 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_3 (Zabs (B)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr_2 (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (A)) (Zabs (size_2)))
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_3) ” &&
  “ ((0 : Int) <= cap_2) ” &&
  “ (size_2 = (0 : Int)) ” &&
  “ (size_3 = (0 : Int)) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr_2 (0 : Int) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr_3 (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr_3 (0 : Int) cap_3)
)

noncomputable def mpz_gcd_divides_check_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (ptr : Int) (size : Int) (cap : Int) (ptr_2 : Int) (size_2 : Int) (cap_2 : Int) (ptr_3 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign B size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign A size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (size = (0 : Int))) (PreH6 : (same_sign (Zgcd (A) (B)) size)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 ≠ (0 : Int))) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_3 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_3 (Zabs (B)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr_2 (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (A)) (Zabs (size_2)))
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_3) ”

noncomputable def mpz_gcd_divides_check_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (ptr : Int) (size : Int) (cap : Int) (ptr_2 : Int) (size_2 : Int) (cap_2 : Int) (ptr_3 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign B size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign A size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (size = (0 : Int))) (PreH6 : (same_sign (Zgcd (A) (B)) size)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 ≠ (0 : Int))) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_3 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_3 (Zabs (B)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr_2 (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (A)) (Zabs (size_2)))
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_2) ”

noncomputable def mpz_gcd_divides_check_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (ptr : Int) (size : Int) (cap : Int) (ptr_2 : Int) (size_2 : Int) (cap_2 : Int) (ptr_3 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign B size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign A size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (size = (0 : Int))) (PreH6 : (same_sign (Zgcd (A) (B)) size)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 ≠ (0 : Int))) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_3 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_3 (Zabs (B)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr_2 (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (A)) (Zabs (size_2)))
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ (size_2 = (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (ptr : Int) (size : Int) (cap : Int) (ptr_2 : Int) (size_2 : Int) (cap_2 : Int) (ptr_3 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign B size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign A size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (size = (0 : Int))) (PreH6 : (same_sign (Zgcd (A) (B)) size)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 ≠ (0 : Int))) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_3 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_3 (Zabs (B)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr_2 (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (A)) (Zabs (size_2)))
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ (size_3 = (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (ptr : Int) (size : Int) (cap : Int) (ptr_2 : Int) (size_2 : Int) (cap_2 : Int) (ptr_3 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign B size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign A size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (size = (0 : Int))) (PreH6 : (same_sign (Zgcd (A) (B)) size)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 ≠ (0 : Int))) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_3 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_3 (Zabs (B)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr_2 (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (A)) (Zabs (size_2)))
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr_2 (0 : Int) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr_3 (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr_3 (0 : Int) cap_3)

noncomputable def mpz_gcd_divides_check_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) ,
forall (PreH1 : (retval_3 = retval_3)) (PreH2 : ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int))) (PreH3 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B))) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))))) (PreH5 : (rv_2 = (0 : Int))) (PreH6 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH7 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH8 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH9 : (rv = (0 : Int))) (PreH10 : (size ≠ (0 : Int))) (PreH11 : (same_sign (Zgcd (A) (B)) size)) (PreH12 : ((Zabs (size)) <= cap)) (PreH13 : (retval_3 ≠ (0 : Int))) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval ≠ (0 : Int))) ,
  (store_Z retval_3 rv_2)
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z retval_2 rv)
  ** (store_Z b B)
  ** (store_Z a A)
|--
  EX pa : Int, EX pb : Int, EX ca : Int, EX cb : Int, EX ra__mp_size : Int, EX rb__mp_size : Int,
  “ ((0 : Int) <= ca) ” &&
  “ ((0 : Int) <= cb) ” &&
  “ (ra__mp_size = (0 : Int)) ” &&
  “ (rb__mp_size = (0 : Int)) ”
  &&  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
) ∨
(
forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))))) (PreH8 : (rv_2 = (0 : Int))) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = (0 : Int))) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_2) ” &&
  “ ((0 : Int) <= cap_3) ” &&
  “ (size_2 = (0 : Int)) ” &&
  “ (size_3 = (0 : Int)) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr_2 (0 : Int) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr (0 : Int) cap_2)
)

noncomputable def mpz_gcd_divides_check_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))))) (PreH8 : (rv_2 = (0 : Int))) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = (0 : Int))) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_2) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))))) (PreH8 : (rv_2 = (0 : Int))) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = (0 : Int))) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_3) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))))) (PreH8 : (rv_2 = (0 : Int))) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = (0 : Int))) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ (size_2 = (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))))) (PreH8 : (rv_2 = (0 : Int))) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = (0 : Int))) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ (size_3 = (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))))) (PreH8 : (rv_2 = (0 : Int))) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = (0 : Int))) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr_2 (0 : Int) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr (0 : Int) cap_2)

noncomputable def mpz_gcd_divides_check_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) ,
forall (PreH1 : (retval_3 = retval_3)) (PreH2 : ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int))) (PreH3 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B))) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))))) (PreH5 : (same_sign rv_2 B)) (PreH6 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH7 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH8 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH9 : (rv = (0 : Int))) (PreH10 : (size ≠ (0 : Int))) (PreH11 : (same_sign (Zgcd (A) (B)) size)) (PreH12 : ((Zabs (size)) <= cap)) (PreH13 : (retval_3 ≠ (0 : Int))) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval ≠ (0 : Int))) ,
  (store_Z retval_3 rv_2)
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z retval_2 rv)
  ** (store_Z b B)
  ** (store_Z a A)
|--
  EX pa : Int, EX pb : Int, EX ca : Int, EX cb : Int, EX ra__mp_size : Int, EX rb__mp_size : Int,
  “ ((0 : Int) <= ca) ” &&
  “ ((0 : Int) <= cb) ” &&
  “ (ra__mp_size = (0 : Int)) ” &&
  “ (rb__mp_size = (0 : Int)) ”
  &&  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
) ∨
(
forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))))) (PreH8 : (same_sign rv_2 B)) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = (0 : Int))) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_2) ” &&
  “ ((0 : Int) <= cap_3) ” &&
  “ (size_2 = (0 : Int)) ” &&
  “ (size_3 = (0 : Int)) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr_2 (0 : Int) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr (0 : Int) cap_2)
)

noncomputable def mpz_gcd_divides_check_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))))) (PreH8 : (same_sign rv_2 B)) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = (0 : Int))) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_2) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))))) (PreH8 : (same_sign rv_2 B)) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = (0 : Int))) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_3) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))))) (PreH8 : (same_sign rv_2 B)) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = (0 : Int))) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ (size_2 = (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))))) (PreH8 : (same_sign rv_2 B)) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = (0 : Int))) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ (size_3 = (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))))) (PreH8 : (same_sign rv_2 B)) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = (0 : Int))) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr_2 (0 : Int) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr (0 : Int) cap_2)

noncomputable def mpz_gcd_divides_check_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) ,
forall (PreH1 : (retval_3 = retval_3)) (PreH2 : ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int))) (PreH3 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B))) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))))) (PreH5 : (rv_2 = (0 : Int))) (PreH6 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH7 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH8 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH9 : (same_sign rv A)) (PreH10 : (size ≠ (0 : Int))) (PreH11 : (same_sign (Zgcd (A) (B)) size)) (PreH12 : ((Zabs (size)) <= cap)) (PreH13 : (retval_3 ≠ (0 : Int))) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval ≠ (0 : Int))) ,
  (store_Z retval_3 rv_2)
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z retval_2 rv)
  ** (store_Z b B)
  ** (store_Z a A)
|--
  EX pa : Int, EX pb : Int, EX ca : Int, EX cb : Int, EX ra__mp_size : Int, EX rb__mp_size : Int,
  “ ((0 : Int) <= ca) ” &&
  “ ((0 : Int) <= cb) ” &&
  “ (ra__mp_size = (0 : Int)) ” &&
  “ (rb__mp_size = (0 : Int)) ”
  &&  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
) ∨
(
forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))))) (PreH8 : (rv_2 = (0 : Int))) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A)) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_2) ” &&
  “ ((0 : Int) <= cap_3) ” &&
  “ (size_2 = (0 : Int)) ” &&
  “ (size_3 = (0 : Int)) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr_2 (0 : Int) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr (0 : Int) cap_2)
)

noncomputable def mpz_gcd_divides_check_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))))) (PreH8 : (rv_2 = (0 : Int))) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A)) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_2) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))))) (PreH8 : (rv_2 = (0 : Int))) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A)) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_3) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))))) (PreH8 : (rv_2 = (0 : Int))) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A)) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ (size_2 = (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))))) (PreH8 : (rv_2 = (0 : Int))) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A)) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ (size_3 = (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))))) (PreH8 : (rv_2 = (0 : Int))) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A)) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr_2 (0 : Int) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr (0 : Int) cap_2)

noncomputable def mpz_gcd_divides_check_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) ,
forall (PreH1 : (retval_3 = retval_3)) (PreH2 : ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int))) (PreH3 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B))) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))))) (PreH5 : (same_sign rv_2 B)) (PreH6 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH7 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH8 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH9 : (same_sign rv A)) (PreH10 : (size ≠ (0 : Int))) (PreH11 : (same_sign (Zgcd (A) (B)) size)) (PreH12 : ((Zabs (size)) <= cap)) (PreH13 : (retval_3 ≠ (0 : Int))) (PreH14 : (retval_2 ≠ (0 : Int))) (PreH15 : (retval ≠ (0 : Int))) ,
  (store_Z retval_3 rv_2)
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z retval_2 rv)
  ** (store_Z b B)
  ** (store_Z a A)
|--
  EX pa : Int, EX pb : Int, EX ca : Int, EX cb : Int, EX ra__mp_size : Int, EX rb__mp_size : Int,
  “ ((0 : Int) <= ca) ” &&
  “ ((0 : Int) <= cb) ” &&
  “ (ra__mp_size = (0 : Int)) ” &&
  “ (rb__mp_size = (0 : Int)) ”
  &&  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
) ∨
(
forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))))) (PreH8 : (same_sign rv_2 B)) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A)) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_2) ” &&
  “ ((0 : Int) <= cap_3) ” &&
  “ (size_2 = (0 : Int)) ” &&
  “ (size_3 = (0 : Int)) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr_2 (0 : Int) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr (0 : Int) cap_2)
)

noncomputable def mpz_gcd_divides_check_entail_wit_2_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))))) (PreH8 : (same_sign rv_2 B)) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A)) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_2) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))))) (PreH8 : (same_sign rv_2 B)) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A)) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ ((0 : Int) <= cap_3) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))))) (PreH8 : (same_sign rv_2 B)) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A)) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ (size_2 = (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))))) (PreH8 : (same_sign rv_2 B)) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A)) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ (size_3 = (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_entail_wit_2_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) ,
forall (PreH1 : (same_sign rv size_3)) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2)) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int))) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B))) + rv_2))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))))) (PreH8 : (same_sign rv_2 B)) (PreH9 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH10 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A)) (PreH13 : (size ≠ (0 : Int))) (PreH14 : (same_sign (Zgcd (A) (B)) size)) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 ≠ (0 : Int))) (PreH17 : (retval_2 ≠ (0 : Int))) (PreH18 : (retval ≠ (0 : Int))) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_3)) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)))
  ** (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)))
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z b B)
  ** (store_Z a A)
|--
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr_2 (0 : Int) cap_3)
  ** (mpd_store_Z_compact UINT_MOD ptr (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr (0 : Int) cap_2)

noncomputable def mpz_gcd_divides_check_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra : Int) (ra__mp_size : Int) (rb : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size = (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ (1 = 1) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z ra (0 : Int))
  ** (store_Z rb (0 : Int))
  ** (store_Z c (Zgcd (A) (B)))
) ∨
(
forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra__mp_size : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size = (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ ((Zabs ((0 : Int))) <= ca) ” &&
  “ (same_sign (0 : Int) (0 : Int)) ” &&
  “ ((Zabs ((0 : Int))) <= cb) ” &&
  “ (same_sign (0 : Int) (0 : Int)) ”
  &&  (uintArray.undef_seg pb (Zabs (rb__mp_size)) cb)
  ** (mpd_store_Z_compact UINT_MOD pb (Zabs ((0 : Int))) (Zabs (rb__mp_size)))
  ** (uintArray.undef_seg pa (Zabs (ra__mp_size)) ca)
  ** (mpd_store_Z_compact UINT_MOD pa (Zabs ((0 : Int))) (Zabs (ra__mp_size)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
)

noncomputable def mpz_gcd_divides_check_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra__mp_size : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size = (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ ((Zabs ((0 : Int))) <= ca) ”

noncomputable def mpz_gcd_divides_check_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra__mp_size : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size = (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ (same_sign (0 : Int) (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_entail_wit_3_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra__mp_size : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size = (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ ((Zabs ((0 : Int))) <= cb) ”

noncomputable def mpz_gcd_divides_check_entail_wit_3_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra__mp_size : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size = (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ (same_sign (0 : Int) (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_entail_wit_3_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra__mp_size : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size = (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  (uintArray.undef_seg pb (Zabs (rb__mp_size)) cb)
  ** (mpd_store_Z_compact UINT_MOD pb (Zabs ((0 : Int))) (Zabs (rb__mp_size)))
  ** (uintArray.undef_seg pa (Zabs (ra__mp_size)) ca)
  ** (mpd_store_Z_compact UINT_MOD pa (Zabs ((0 : Int))) (Zabs (ra__mp_size)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))

noncomputable def mpz_gcd_divides_check_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra : Int) (ra__mp_size : Int) (rb : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size = (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (ra__mp_size))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (ca))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pa))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (rb__mp_size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cb))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (pb))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ (1 = 1) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z ra (0 : Int))
  ** (store_Z rb (0 : Int))
  ** (store_Z c (Zgcd (A) (B)))
) ∨
(
forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra__mp_size : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size = (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ ((Zabs ((0 : Int))) <= ca) ” &&
  “ (same_sign (0 : Int) (0 : Int)) ” &&
  “ ((Zabs ((0 : Int))) <= cb) ” &&
  “ (same_sign (0 : Int) (0 : Int)) ”
  &&  (uintArray.undef_seg pb (Zabs (rb__mp_size)) cb)
  ** (mpd_store_Z_compact UINT_MOD pb (Zabs ((0 : Int))) (Zabs (rb__mp_size)))
  ** (uintArray.undef_seg pa (Zabs (ra__mp_size)) ca)
  ** (mpd_store_Z_compact UINT_MOD pa (Zabs ((0 : Int))) (Zabs (ra__mp_size)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
)

noncomputable def mpz_gcd_divides_check_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra__mp_size : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size = (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ ((Zabs ((0 : Int))) <= ca) ”

noncomputable def mpz_gcd_divides_check_entail_wit_3_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra__mp_size : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size = (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ (same_sign (0 : Int) (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_entail_wit_3_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra__mp_size : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size = (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ ((Zabs ((0 : Int))) <= cb) ”

noncomputable def mpz_gcd_divides_check_entail_wit_3_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra__mp_size : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size = (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  “ (same_sign (0 : Int) (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_entail_wit_3_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (pa : Int) (pb : Int) (ca : Int) (cb : Int) (ra__mp_size : Int) (rb__mp_size : Int) (c : Int) ,
forall (PreH1 : (rb__mp_size = (0 : Int))) (PreH2 : (ra__mp_size = (0 : Int))) (PreH3 : ((0 : Int) <= ca)) (PreH4 : ((0 : Int) <= cb)) (PreH5 : (ra__mp_size = (0 : Int))) (PreH6 : (rb__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
  ** (mpd_store_Z_compact UINT_MOD pa (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pa (0 : Int) ca)
  ** (mpd_store_Z_compact UINT_MOD pb (0 : Int) (0 : Int))
  ** (uintArray.undef_seg pb (0 : Int) cb)
|--
  (uintArray.undef_seg pb (Zabs (rb__mp_size)) cb)
  ** (mpd_store_Z_compact UINT_MOD pb (Zabs ((0 : Int))) (Zabs (rb__mp_size)))
  ** (uintArray.undef_seg pa (Zabs (ra__mp_size)) ca)
  ** (mpd_store_Z_compact UINT_MOD pa (Zabs ((0 : Int))) (Zabs (ra__mp_size)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))

noncomputable def mpz_gcd_divides_check_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (a : Int) (b : Int) (ok : Int) ,
forall (PreH1 : (ok = 1)) ,
  (store_Z a A)
  ** (store_Z b B)
|--
  “ (ok = 1) ” &&
  “ (Z.divide (Zgcd (A) (B)) A) ” &&
  “ (Z.divide (Zgcd (A) (B)) B) ”
  &&  (store_Z a A)
  ** (store_Z b B)
) ∨
(
forall (A : Int) (B : Int) (ok : Int) ,
forall (PreH1 : (ok = 1)) ,
  TT && emp 
|--
  “ (Z.divide (Zgcd (A) (B)) B) ” &&
  “ (Z.divide (Zgcd (A) (B)) A) ”
  &&  emp
)

noncomputable def mpz_gcd_divides_check_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (ok : Int) ,
forall (PreH1 : (ok = 1)) ,
  (Z.divide (Zgcd (A) (B)) B)

noncomputable def mpz_gcd_divides_check_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (ok : Int) ,
forall (PreH1 : (ok = 1)) ,
  (Z.divide (Zgcd (A) (B)) A)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) ,
  (store_Z a A)
  ** (store_Z b B)
|--
  (store_Z a A)
  ** (store_Z b B)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) ,
  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) ,
  ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) ,
  (store_Z retval (0 : Int))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z retval (0 : Int))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) ,
  (store_Z retval_2 (0 : Int))
  ** (store_Z retval (0 : Int))
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_3) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z retval_2 (0 : Int))
  ** (store_Z retval (0 : Int))
  ** (store_Z a A)
  ** (store_Z b B)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) ,
  (store_Z retval_3 (0 : Int))
  ** (store_Z retval_2 (0 : Int))
  ** (store_Z retval (0 : Int))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (store_Z retval_2 (0 : Int))
  ** (store_Z a A)
  ** (store_Z retval_3 (0 : Int))
  ** (store_Z retval (0 : Int))
  ** (store_Z b B)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) ,
  (store_Z retval_2 A)
  ** (store_Z a A)
  ** (store_Z retval_3 (0 : Int))
  ** (store_Z retval (0 : Int))
  ** (store_Z b B)
|--
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (store_Z retval_3 (0 : Int))
  ** (store_Z b B)
  ** (store_Z retval_2 A)
  ** (store_Z a A)
  ** (store_Z retval (0 : Int))

noncomputable def mpz_gcd_divides_check_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) ,
  (store_Z retval_3 B)
  ** (store_Z b B)
  ** (store_Z retval_2 A)
  ** (store_Z a A)
  ** (store_Z retval (0 : Int))
|--
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (store_Z retval (0 : Int))
  ** (store_Z retval_2 A)
  ** (store_Z retval_3 B)
  ** (store_Z b B)
  ** (store_Z a A)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) ,
  (store_Z retval (Zgcd (A) (B)))
  ** (store_Z retval_2 A)
  ** (store_Z retval_3 B)
  ** (store_Z b B)
  ** (store_Z a A)
|--
  EX ptr : Int, EX size : Int, EX cap : Int,
  “ (same_sign (Zgcd (A) (B)) size) ” &&
  “ ((Zabs (size)) <= cap) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** (uintArray.undef_seg ptr (Zabs (size)) cap)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** (store_Z retval_2 A)
  ** (store_Z retval_3 B)
  ** (store_Z b B)
  ** (store_Z a A)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_11_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (ptr : Int) (size : Int) (cap : Int) ,
forall (PreH1 : (size ≠ (0 : Int))) (PreH2 : (same_sign (Zgcd (A) (B)) size)) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_3 ≠ (0 : Int))) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** (uintArray.undef_seg ptr (Zabs (size)) cap)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** (store_Z retval_2 A)
  ** (store_Z retval_3 B)
  ** (store_Z b B)
  ** (store_Z a A)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "rb" ) )) # Ptr |-> (retval_3))
  ** ((( &( "ra" ) )) # Ptr |-> (retval_2))
  ** ((( &( "c" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ ((Zgcd (A) (B)) ≠ (0 : Int)) ”
) ∨
(
forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (ptr : Int) (size : Int) (cap : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (size ≠ (0 : Int))) (PreH6 : (same_sign (Zgcd (A) (B)) size)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 ≠ (0 : Int))) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** (uintArray.undef_seg ptr (Zabs (size)) cap)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** (store_Z retval_2 A)
  ** (store_Z retval_3 B)
  ** (store_Z b B)
  ** (store_Z a A)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "rb" ) )) # Ptr |-> (retval_3))
  ** ((( &( "ra" ) )) # Ptr |-> (retval_2))
  ** ((( &( "c" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ ((Zgcd (A) (B)) ≠ (0 : Int)) ”
)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_11_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (ptr : Int) (size : Int) (cap : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (size ≠ (0 : Int))) (PreH6 : (same_sign (Zgcd (A) (B)) size)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 ≠ (0 : Int))) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** (uintArray.undef_seg ptr (Zabs (size)) cap)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** (store_Z retval_2 A)
  ** (store_Z retval_3 B)
  ** (store_Z b B)
  ** (store_Z a A)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "rb" ) )) # Ptr |-> (retval_3))
  ** ((( &( "ra" ) )) # Ptr |-> (retval_2))
  ** ((( &( "c" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
|--
  “ ((Zgcd (A) (B)) ≠ (0 : Int)) ”

noncomputable def mpz_gcd_divides_check_partial_solve_wit_11_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (ptr : Int) (size : Int) (cap : Int) ,
forall (PreH1 : (size ≠ (0 : Int))) (PreH2 : (same_sign (Zgcd (A) (B)) size)) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_3 ≠ (0 : Int))) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** (uintArray.undef_seg ptr (Zabs (size)) cap)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** (store_Z retval_2 A)
  ** (store_Z retval_3 B)
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ (retval_2 = retval_2) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ ((Zgcd (A) (B)) ≠ (0 : Int)) ” &&
  “ (size ≠ (0 : Int)) ” &&
  “ (same_sign (Zgcd (A) (B)) size) ” &&
  “ ((Zabs (size)) <= cap) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (store_Z retval_2 A)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (store_Z retval_3 B)
  ** (store_Z b B)
  ** (store_Z a A)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  mpz_gcd_divides_check_partial_solve_wit_11_pure (programVariables := programVariables) -> mpz_gcd_divides_check_partial_solve_wit_11_aux (programVariables := programVariables)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) ,
forall (PreH1 : (retval_2 = retval_2)) (PreH2 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH3 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH4 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH5 : (rv = (0 : Int))) (PreH6 : (size ≠ (0 : Int))) (PreH7 : (same_sign (Zgcd (A) (B)) size)) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (retval_3 ≠ (0 : Int))) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) ,
  (store_Z retval_2 rv)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (store_Z retval_3 B)
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ (retval_3 = retval_3) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ ((Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)) ≠ (0 : Int)) ” &&
  “ ((Zgcd (A) (B)) ≠ (0 : Int)) ” &&
  “ (A = ((qv * (Zgcd (A) (B))) + rv)) ” &&
  “ ((Zabs (rv)) < (Zabs ((Zgcd (A) (B))))) ” &&
  “ (rv = (0 : Int)) ” &&
  “ (size ≠ (0 : Int)) ” &&
  “ (same_sign (Zgcd (A) (B)) size) ” &&
  “ ((Zabs (size)) <= cap) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (store_Z retval_3 B)
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + (0 : Int))) (B)))
  ** (store_Z retval_2 rv)
  ** (store_Z b B)
  ** (store_Z a A)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) ,
forall (PreH1 : (retval_2 = retval_2)) (PreH2 : ((Zgcd (A) (B)) ≠ (0 : Int))) (PreH3 : (A = ((qv * (Zgcd (A) (B))) + rv))) (PreH4 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH5 : (same_sign rv A)) (PreH6 : (size ≠ (0 : Int))) (PreH7 : (same_sign (Zgcd (A) (B)) size)) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (retval_3 ≠ (0 : Int))) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) ,
  (store_Z retval_2 rv)
  ** (store_Z retval (Zgcd (A) (B)))
  ** (store_Z retval_3 B)
  ** (store_Z b B)
  ** (store_Z a A)
|--
  “ (retval_3 = retval_3) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ ((Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)) ≠ (0 : Int)) ” &&
  “ ((Zgcd (A) (B)) ≠ (0 : Int)) ” &&
  “ (A = ((qv * (Zgcd (A) (B))) + rv)) ” &&
  “ ((Zabs (rv)) < (Zabs ((Zgcd (A) (B))))) ” &&
  “ (same_sign rv A) ” &&
  “ (size ≠ (0 : Int)) ” &&
  “ (same_sign (Zgcd (A) (B)) size) ” &&
  “ ((Zabs (size)) <= cap) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (store_Z retval_3 B)
  ** (store_Z retval (Zgcd (((qv * (Zgcd (A) (B))) + rv)) (B)))
  ** (store_Z retval_2 rv)
  ** (store_Z b B)
  ** (store_Z a A)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (ok : Int) (ra : Int) (rb : Int) (c : Int) ,
forall (PreH1 : (ok = 1)) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z ra (0 : Int))
  ** (store_Z rb (0 : Int))
  ** (store_Z c (Zgcd (A) (B)))
|--
  “ (ok = 1) ”
  &&  (store_Z rb (0 : Int))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z ra (0 : Int))
  ** (store_Z c (Zgcd (A) (B)))

noncomputable def mpz_gcd_divides_check_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (ok : Int) (ra : Int) (rb : Int) (c : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (ok = 1)) ,
  ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z ra (0 : Int))
  ** (store_Z c (Zgcd (A) (B)))
|--
  “ (ok = 1) ”
  &&  (store_Z ra (0 : Int))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))

noncomputable def mpz_gcd_divides_check_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (ok : Int) (ra : Int) (rb : Int) (c : Int) (size : Int) (cap : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) ,
forall (PreH1 : (ok = 1)) ,
  ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap_2))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr_2))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z c (Zgcd (A) (B)))
|--
  “ (ok = 1) ”
  &&  (store_Z c (Zgcd (A) (B)))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap_2))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr_2))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z b B)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (ok : Int) (ra : Int) (rb : Int) (c : Int) (size : Int) (cap : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) (size_3 : Int) (cap_3 : Int) (ptr_3 : Int) ,
forall (PreH1 : (ok = 1)) ,
  ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size_3))
  ** ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap_3))
  ** ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr_3))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap_2))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr_2))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (ok = 1) ”
  &&  ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((rb) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size_3))
  ** ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap_3))
  ** ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr_3))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap_2))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr_2))
  ** (store_Z a A)
  ** (store_Z b B)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (ok : Int) (ra : Int) (c : Int) (size : Int) (cap : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) ,
forall (PreH1 : (ok = 1)) ,
  ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap_2))
  ** ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr_2))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (ok = 1) ”
  &&  ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((ra) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap_2))
  ** ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr_2))
  ** (store_Z a A)
  ** (store_Z b B)

noncomputable def mpz_gcd_divides_check_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.mpz_gcd_divides_check_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (ok : Int) (c : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (ok = 1)) ,
  ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (ok = 1) ”
  &&  ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((c) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z b B)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_mpz_gcd_divides_check_safety_wit_1 : mpz_gcd_divides_check_safety_wit_1 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_safety_wit_2 : mpz_gcd_divides_check_safety_wit_2 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_safety_wit_3 : mpz_gcd_divides_check_safety_wit_3 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_safety_wit_4 : mpz_gcd_divides_check_safety_wit_4 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_safety_wit_5 : mpz_gcd_divides_check_safety_wit_5 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_safety_wit_6 : mpz_gcd_divides_check_safety_wit_6 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_safety_wit_7 : mpz_gcd_divides_check_safety_wit_7 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_safety_wit_8 : mpz_gcd_divides_check_safety_wit_8 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_safety_wit_9 : mpz_gcd_divides_check_safety_wit_9 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_1 : mpz_gcd_divides_check_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_2 : mpz_gcd_divides_check_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_3 : mpz_gcd_divides_check_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_4 : mpz_gcd_divides_check_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_5 : mpz_gcd_divides_check_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_6 : mpz_gcd_divides_check_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_7 : mpz_gcd_divides_check_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_8 : mpz_gcd_divides_check_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_9 : mpz_gcd_divides_check_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_10 : mpz_gcd_divides_check_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_11 : mpz_gcd_divides_check_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_12 : mpz_gcd_divides_check_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_13 : mpz_gcd_divides_check_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_14 : mpz_gcd_divides_check_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_15 : mpz_gcd_divides_check_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_16 : mpz_gcd_divides_check_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_17 : mpz_gcd_divides_check_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_18 : mpz_gcd_divides_check_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_19 : mpz_gcd_divides_check_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_entail_wit_1 : mpz_gcd_divides_check_entail_wit_1 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_entail_wit_2_1 : mpz_gcd_divides_check_entail_wit_2_1 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_entail_wit_2_2 : mpz_gcd_divides_check_entail_wit_2_2 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_entail_wit_2_3 : mpz_gcd_divides_check_entail_wit_2_3 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_entail_wit_2_4 : mpz_gcd_divides_check_entail_wit_2_4 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_entail_wit_3_1 : mpz_gcd_divides_check_entail_wit_3_1 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_entail_wit_3_2 : mpz_gcd_divides_check_entail_wit_3_2 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_return_wit_1 : mpz_gcd_divides_check_return_wit_1 (programVariables := programVariables)
  proof_of_mpz_gcd_divides_check_partial_solve_wit_11_pure : mpz_gcd_divides_check_partial_solve_wit_11_pure (programVariables := programVariables)

end SimpleC.EE.test_code_verify.mpz_gcd_divides_check_goal
