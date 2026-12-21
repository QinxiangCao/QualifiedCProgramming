import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program
import SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program_spec
import SimpleC.EE.test_code_verify.gmp_def_h_program
import SimpleC.EE.test_code_verify.gmp_model
import SimpleC.EE.test_code_verify.di_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.test_mpz_div_identity_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program
open SimpleC.EE.test_code_verify.gmp_def_h_program
open SimpleC.EE.test_code_verify.gmp_model
open SimpleC.EE.test_code_verify.di_model
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance test_mpz_div_identity_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def check_mpz_div_identity_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (((B * Q) + R_2) < A)) (PreH2 : (retval_2 = (-1))) (PreH3 : (retval ≠ (0 : Int))) ,
  (store_Z retval ((B * Q) + R_2))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "reconstructed" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "r" ) )) # Ptr |-> (r))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_mpz_div_identity_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (((B * Q) + R_2) = A)) (PreH2 : (retval_2 = (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) ,
  (store_Z retval ((B * Q) + R_2))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "reconstructed" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "r" ) )) # Ptr |-> (r))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_mpz_div_identity_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (((B * Q) + R_2) > A)) (PreH2 : (retval_2 = 1)) (PreH3 : (retval ≠ (0 : Int))) ,
  (store_Z retval ((B * Q) + R_2))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "reconstructed" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "r" ) )) # Ptr |-> (r))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_mpz_div_identity_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (((B * Q) + R_2) < A)) (PreH3 : (retval_2 = (-1))) (PreH4 : (retval ≠ (0 : Int))) ,
  (store_Z retval ((B * Q) + R_2))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "reconstructed" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "r" ) )) # Ptr |-> (r))
|--
  “ False ”

noncomputable def check_mpz_div_identity_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((B * Q) + R_2) = A)) (PreH3 : (retval_2 = (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) ,
  (store_Z retval ((B * Q) + R_2))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "reconstructed" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "r" ) )) # Ptr |-> (r))
|--
  “ False ”

noncomputable def check_mpz_div_identity_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (((B * Q) + R_2) > A)) (PreH3 : (retval_2 = 1)) (PreH4 : (retval ≠ (0 : Int))) ,
  (store_Z retval ((B * Q) + R_2))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "reconstructed" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "r" ) )) # Ptr |-> (r))
|--
  “ False ”

noncomputable def check_mpz_div_identity_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((B * Q) + R_2) < A)) (PreH3 : (retval_2 = (-1))) (PreH4 : (retval ≠ (0 : Int))) ,
  (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
|--
  “ ((0 : Int) = ( Bool.toInt  (( BEq.beq  (A) (((B * Q) + R_2)))))) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** (store_Z r R_2)
) ∨
(
forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((B * Q) + R_2) < A)) (PreH3 : (retval_2 = (-1))) (PreH4 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) = ( Bool.toInt  (( BEq.beq  (A) (((B * Q) + R_2)))))) ”
  &&  emp
)

noncomputable def check_mpz_div_identity_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((B * Q) + R_2) < A)) (PreH3 : (retval_2 = (-1))) (PreH4 : (retval ≠ (0 : Int))) ,
  ((0 : Int) = ( Bool.toInt  (( BEq.beq  (A) (((B * Q) + R_2))))))

noncomputable def check_mpz_div_identity_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (((B * Q) + R_2) = A)) (PreH3 : (retval_2 = (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) ,
  (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
|--
  “ (1 = ( Bool.toInt  (( BEq.beq  (A) (((B * Q) + R_2)))))) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** (store_Z r R_2)
) ∨
(
forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (((B * Q) + R_2) = A)) (PreH3 : (retval_2 = (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (1 = ( Bool.toInt  (( BEq.beq  (((B * Q) + R_2)) (((B * Q) + R_2)))))) ”
  &&  emp
)

noncomputable def check_mpz_div_identity_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (((B * Q) + R_2) = A)) (PreH3 : (retval_2 = (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) ,
  (1 = ( Bool.toInt  (( BEq.beq  (((B * Q) + R_2)) (((B * Q) + R_2))))))

noncomputable def check_mpz_div_identity_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((B * Q) + R_2) > A)) (PreH3 : (retval_2 = 1)) (PreH4 : (retval ≠ (0 : Int))) ,
  (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
|--
  “ ((0 : Int) = ( Bool.toInt  (( BEq.beq  (A) (((B * Q) + R_2)))))) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** (store_Z r R_2)
) ∨
(
forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((B * Q) + R_2) > A)) (PreH3 : (retval_2 = 1)) (PreH4 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) = ( Bool.toInt  (( BEq.beq  (A) (((B * Q) + R_2)))))) ”
  &&  emp
)

noncomputable def check_mpz_div_identity_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((B * Q) + R_2) > A)) (PreH3 : (retval_2 = 1)) (PreH4 : (retval ≠ (0 : Int))) ,
  ((0 : Int) = ( Bool.toInt  (( BEq.beq  (A) (((B * Q) + R_2))))))

noncomputable def check_mpz_div_identity_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** (store_Z r R_2)
|--
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** (store_Z r R_2)

noncomputable def check_mpz_div_identity_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** (store_Z r R_2)
|--
  “ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** (store_Z r R_2)

noncomputable def check_mpz_div_identity_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) ,
  (store_Z retval (0 : Int))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** (store_Z r R_2)
|--
  “ (retval ≠ (0 : Int)) ”
  &&  (store_Z retval (0 : Int))
  ** (store_Z b B)
  ** (store_Z q Q)
  ** (store_Z a A)
  ** (store_Z r R_2)

noncomputable def check_mpz_div_identity_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) ,
  (store_Z retval (B * Q))
  ** (store_Z b B)
  ** (store_Z q Q)
  ** (store_Z a A)
  ** (store_Z r R_2)
|--
  “ (retval = retval) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (store_Z retval (B * Q))
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** (store_Z a A)

noncomputable def check_mpz_div_identity_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) ,
  (store_Z retval ((B * Q) + R_2))
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
  ** (store_Z a A)
|--
  “ (retval ≠ (0 : Int)) ”
  &&  (store_Z retval ((B * Q) + R_2))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)

noncomputable def check_mpz_div_identity_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((B * Q) + R_2) < A)) (PreH3 : (retval_2 = (-1))) (PreH4 : (retval ≠ (0 : Int))) ,
  (store_Z retval ((B * Q) + R_2))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
|--
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((B * Q) + R_2) < A) ” &&
  “ (retval_2 = (-1)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (store_Z retval ((B * Q) + R_2))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)

noncomputable def check_mpz_div_identity_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (((B * Q) + R_2) = A)) (PreH3 : (retval_2 = (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) ,
  (store_Z retval ((B * Q) + R_2))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
|--
  “ (retval_2 = (0 : Int)) ” &&
  “ (((B * Q) + R_2) = A) ” &&
  “ (retval_2 = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (store_Z retval ((B * Q) + R_2))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)

noncomputable def check_mpz_div_identity_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((B * Q) + R_2) > A)) (PreH3 : (retval_2 = 1)) (PreH4 : (retval ≠ (0 : Int))) ,
  (store_Z retval ((B * Q) + R_2))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
|--
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((B * Q) + R_2) > A) ” &&
  “ (retval_2 = 1) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (store_Z retval ((B * Q) + R_2))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)

noncomputable def check_mpz_div_identity_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((B * Q) + R_2) < A)) (PreH3 : (retval_2 = (-1))) (PreH4 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
|--
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((B * Q) + R_2) < A) ” &&
  “ (retval_2 = (-1)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)

noncomputable def check_mpz_div_identity_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : (((B * Q) + R_2) = A)) (PreH3 : (retval_2 = (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
|--
  “ (retval_2 = (0 : Int)) ” &&
  “ (((B * Q) + R_2) = A) ” &&
  “ (retval_2 = (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)

noncomputable def check_mpz_div_identity_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (Q : Int) (R_2 : Int) (a : Int) (b : Int) (q : Int) (r : Int) (retval : Int) (retval_2 : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((B * Q) + R_2) > A)) (PreH3 : (retval_2 = 1)) (PreH4 : (retval ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)
|--
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((B * Q) + R_2) > A) ” &&
  “ (retval_2 = 1) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z r R_2)
  ** (store_Z b B)
  ** (store_Z q Q)

noncomputable def test_mpz_div_identity_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (B ≠ (0 : Int))) ,
  (optional_store_Z (0 : Int) (0 : Int))
  ** (store_Z retval_2 (0 : Int))
  ** (store_Z retval (0 : Int))
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Ptr |-> (retval_2))
  ** ((( &( "q" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def test_mpz_div_identity_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (B ≠ (0 : Int))) ,
  (optional_store_Z (0 : Int) (0 : Int))
  ** (store_Z retval_2 (0 : Int))
  ** (store_Z retval (0 : Int))
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Ptr |-> (retval_2))
  ** ((( &( "q" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def test_mpz_div_identity_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + (0 : Int))) (((B * qv) + (0 : Int)))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = (0 : Int))) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  (store_Z a ((qv_2 * B) + (0 : Int)))
  ** (store_Z b B)
  ** (optional_store_Z (0 : Int) rv)
|--
  “ (retval_4 = 1) ” &&
  “ (A = ((B * (Z.quot A B)) + (Z.rem A B))) ”
  &&  (store_Z a A)
  ** (store_Z b B)
) ∨
(
forall (A : Int) (B : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + (0 : Int))) (((B * qv) + (0 : Int)))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = (0 : Int))) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  (optional_store_Z (0 : Int) rv)
|--
  “ (((qv_2 * B) + (0 : Int)) = ((B * (Z.quot ((qv_2 * B) + (0 : Int)) B)) + (Z.rem ((qv_2 * B) + (0 : Int)) B))) ” &&
  “ (retval_4 = 1) ”
  &&  emp
)

noncomputable def test_mpz_div_identity_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + (0 : Int))) (((B * qv) + (0 : Int)))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = (0 : Int))) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  (optional_store_Z (0 : Int) rv)
|--
  “ (((qv_2 * B) + (0 : Int)) = ((B * (Z.quot ((qv_2 * B) + (0 : Int)) B)) + (Z.rem ((qv_2 * B) + (0 : Int)) B))) ”

noncomputable def test_mpz_div_identity_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + (0 : Int))) (((B * qv) + (0 : Int)))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = (0 : Int))) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  (optional_store_Z (0 : Int) rv)
|--
  “ (retval_4 = 1) ”

noncomputable def test_mpz_div_identity_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + (0 : Int))) (((B * qv) + (0 : Int)))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = (0 : Int))) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  (optional_store_Z (0 : Int) rv)
|--
  TT && emp 

noncomputable def test_mpz_div_identity_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + rv_2)) (((B * qv) + rv_2))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A)) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  (store_Z a ((qv_2 * B) + rv_2))
  ** (store_Z b B)
  ** (optional_store_Z (0 : Int) rv)
|--
  “ (retval_4 = 1) ” &&
  “ (A = ((B * (Z.quot A B)) + (Z.rem A B))) ”
  &&  (store_Z a A)
  ** (store_Z b B)
) ∨
(
forall (A : Int) (B : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + rv_2)) (((B * qv) + rv_2))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A)) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  (optional_store_Z (0 : Int) rv)
|--
  “ (((qv_2 * B) + rv_2) = ((B * (Z.quot ((qv_2 * B) + rv_2) B)) + (Z.rem ((qv_2 * B) + rv_2) B))) ” &&
  “ (retval_4 = 1) ”
  &&  emp
)

noncomputable def test_mpz_div_identity_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + rv_2)) (((B * qv) + rv_2))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A)) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  (optional_store_Z (0 : Int) rv)
|--
  “ (((qv_2 * B) + rv_2) = ((B * (Z.quot ((qv_2 * B) + rv_2) B)) + (Z.rem ((qv_2 * B) + rv_2) B))) ”

noncomputable def test_mpz_div_identity_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + rv_2)) (((B * qv) + rv_2))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A)) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  (optional_store_Z (0 : Int) rv)
|--
  “ (retval_4 = 1) ”

noncomputable def test_mpz_div_identity_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + rv_2)) (((B * qv) + rv_2))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A)) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  (optional_store_Z (0 : Int) rv)
|--
  TT && emp 

noncomputable def test_mpz_div_identity_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) ,
forall (PreH1 : (B ≠ (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
|--
  “ (B ≠ (0 : Int)) ”
  &&  (store_Z a A)
  ** (store_Z b B)

noncomputable def test_mpz_div_identity_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (B ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)

noncomputable def test_mpz_div_identity_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (B ≠ (0 : Int))) ,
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
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)

noncomputable def test_mpz_div_identity_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (B ≠ (0 : Int))) ,
  (store_Z retval (0 : Int))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z retval (0 : Int))
  ** (store_Z a A)
  ** (store_Z b B)

noncomputable def test_mpz_div_identity_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (B ≠ (0 : Int))) ,
  (store_Z retval_2 (0 : Int))
  ** (store_Z retval (0 : Int))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  (store_Z retval_2 (0 : Int))
  ** (store_Z retval (0 : Int))
  ** (store_Z a A)
  ** (store_Z b B)

noncomputable def test_mpz_div_identity_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (B ≠ (0 : Int))) ,
  (optional_store_Z (0 : Int) (0 : Int))
  ** (store_Z retval_2 (0 : Int))
  ** (store_Z retval (0 : Int))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (retval = retval) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (a = a) ” &&
  “ (b = b) ” &&
  “ (2 = 2) ” &&
  “ (B ≠ (0 : Int)) ” &&
  “ (2 = 2) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (optional_store_Z retval (0 : Int))
  ** (optional_store_Z (0 : Int) (0 : Int))
  ** (store_Z retval_2 (0 : Int))

noncomputable def test_mpz_div_identity_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) ,
forall (PreH1 : (mpz_div_qr_math 2 A B qv rv)) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 1)) (PreH4 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (B ≠ (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (optional_store_Z retval qv)
  ** (optional_store_Z (0 : Int) rv)
  ** (store_Z retval_2 (0 : Int))
|--
  “ (mpz_div_qr_math 2 A B qv rv) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 <= 1) ” &&
  “ (mpz_div_qr_ret_ok retval_3 rv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  (store_Z retval_2 (0 : Int))
  ** (store_Z a A)
  ** (store_Z retval qv)
  ** (store_Z b B)
  ** (optional_store_Z (0 : Int) rv)

noncomputable def test_mpz_div_identity_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) ,
forall (PreH1 : (mpz_div_qr_math 2 A B qv rv)) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 1)) (PreH4 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (B ≠ (0 : Int))) ,
  (store_Z retval_2 A)
  ** (store_Z a A)
  ** (store_Z retval qv)
  ** (store_Z b B)
  ** (optional_store_Z (0 : Int) rv)
|--
  “ (retval_2 = retval_2) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ” &&
  “ (mpz_div_qr_math 2 A B qv rv) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 <= 1) ” &&
  “ (mpz_div_qr_ret_ok retval_3 rv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  (store_Z retval_2 A)
  ** (store_Z b B)
  ** (store_Z a A)
  ** (store_Z retval qv)
  ** (optional_store_Z (0 : Int) rv)

noncomputable def test_mpz_div_identity_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) ,
forall (PreH1 : (retval_2 = retval_2)) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = (0 : Int))) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  (store_Z retval_2 rv_2)
  ** (store_Z b B)
  ** (store_Z a A)
  ** (store_Z retval qv)
  ** (optional_store_Z (0 : Int) rv)
|--
  “ (B ≠ (0 : Int)) ” &&
  “ (A = ((qv_2 * B) + rv_2)) ” &&
  “ ((Zabs (rv_2)) < (Zabs (B))) ” &&
  “ (rv_2 = (0 : Int)) ” &&
  “ (mpz_div_qr_math 2 A B qv rv) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 <= 1) ” &&
  “ (mpz_div_qr_ret_ok retval_3 rv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  (store_Z a ((qv_2 * B) + (0 : Int)))
  ** (store_Z b B)
  ** (store_Z retval qv)
  ** (store_Z retval_2 (0 : Int))
  ** (optional_store_Z (0 : Int) rv)

noncomputable def test_mpz_div_identity_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) ,
forall (PreH1 : (retval_2 = retval_2)) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A)) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  (store_Z retval_2 rv_2)
  ** (store_Z b B)
  ** (store_Z a A)
  ** (store_Z retval qv)
  ** (optional_store_Z (0 : Int) rv)
|--
  “ (B ≠ (0 : Int)) ” &&
  “ (A = ((qv_2 * B) + rv_2)) ” &&
  “ ((Zabs (rv_2)) < (Zabs (B))) ” &&
  “ (same_sign rv_2 A) ” &&
  “ (mpz_div_qr_math 2 A B qv rv) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 <= 1) ” &&
  “ (mpz_div_qr_ret_ok retval_3 rv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  (store_Z a ((qv_2 * B) + rv_2))
  ** (store_Z b B)
  ** (store_Z retval qv)
  ** (store_Z retval_2 rv_2)
  ** (optional_store_Z (0 : Int) rv)

noncomputable def test_mpz_div_identity_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + (0 : Int))) (((B * qv) + (0 : Int)))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = (0 : Int))) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  (store_Z a ((qv_2 * B) + (0 : Int)))
  ** (store_Z b B)
  ** (store_Z retval qv)
  ** (store_Z retval_2 (0 : Int))
  ** (optional_store_Z (0 : Int) rv)
|--
  “ (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + (0 : Int))) (((B * qv) + (0 : Int))))))) ” &&
  “ (B ≠ (0 : Int)) ” &&
  “ (A = ((qv_2 * B) + rv_2)) ” &&
  “ ((Zabs (rv_2)) < (Zabs (B))) ” &&
  “ (rv_2 = (0 : Int)) ” &&
  “ (mpz_div_qr_math 2 A B qv rv) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 <= 1) ” &&
  “ (mpz_div_qr_ret_ok retval_3 rv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  (store_Z retval_2 (0 : Int))
  ** (store_Z a ((qv_2 * B) + (0 : Int)))
  ** (store_Z b B)
  ** (store_Z retval qv)
  ** (optional_store_Z (0 : Int) rv)

noncomputable def test_mpz_div_identity_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + rv_2)) (((B * qv) + rv_2))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A)) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  (store_Z a ((qv_2 * B) + rv_2))
  ** (store_Z b B)
  ** (store_Z retval qv)
  ** (store_Z retval_2 rv_2)
  ** (optional_store_Z (0 : Int) rv)
|--
  “ (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + rv_2)) (((B * qv) + rv_2)))))) ” &&
  “ (B ≠ (0 : Int)) ” &&
  “ (A = ((qv_2 * B) + rv_2)) ” &&
  “ ((Zabs (rv_2)) < (Zabs (B))) ” &&
  “ (same_sign rv_2 A) ” &&
  “ (mpz_div_qr_math 2 A B qv rv) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 <= 1) ” &&
  “ (mpz_div_qr_ret_ok retval_3 rv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  (store_Z retval_2 rv_2)
  ** (store_Z a ((qv_2 * B) + rv_2))
  ** (store_Z b B)
  ** (store_Z retval qv)
  ** (optional_store_Z (0 : Int) rv)

noncomputable def test_mpz_div_identity_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + (0 : Int))) (((B * qv) + (0 : Int)))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = (0 : Int))) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a ((qv_2 * B) + (0 : Int)))
  ** (store_Z b B)
  ** (store_Z retval qv)
  ** (optional_store_Z (0 : Int) rv)
|--
  “ (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + (0 : Int))) (((B * qv) + (0 : Int))))))) ” &&
  “ (B ≠ (0 : Int)) ” &&
  “ (A = ((qv_2 * B) + rv_2)) ” &&
  “ ((Zabs (rv_2)) < (Zabs (B))) ” &&
  “ (rv_2 = (0 : Int)) ” &&
  “ (mpz_div_qr_math 2 A B qv rv) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 <= 1) ” &&
  “ (mpz_div_qr_ret_ok retval_3 rv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  (store_Z retval qv)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a ((qv_2 * B) + (0 : Int)))
  ** (store_Z b B)
  ** (optional_store_Z (0 : Int) rv)

noncomputable def test_mpz_div_identity_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + rv_2)) (((B * qv) + rv_2))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A)) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a ((qv_2 * B) + rv_2))
  ** (store_Z b B)
  ** (store_Z retval qv)
  ** (optional_store_Z (0 : Int) rv)
|--
  “ (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + rv_2)) (((B * qv) + rv_2)))))) ” &&
  “ (B ≠ (0 : Int)) ” &&
  “ (A = ((qv_2 * B) + rv_2)) ” &&
  “ ((Zabs (rv_2)) < (Zabs (B))) ” &&
  “ (same_sign rv_2 A) ” &&
  “ (mpz_div_qr_math 2 A B qv rv) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 <= 1) ” &&
  “ (mpz_div_qr_ret_ok retval_3 rv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  (store_Z retval qv)
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a ((qv_2 * B) + rv_2))
  ** (store_Z b B)
  ** (optional_store_Z (0 : Int) rv)

noncomputable def test_mpz_div_identity_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) (size : Int) (cap : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + (0 : Int))) (((B * qv) + (0 : Int)))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = (0 : Int))) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap_2))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr_2))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a ((qv_2 * B) + (0 : Int)))
  ** (store_Z b B)
  ** (optional_store_Z (0 : Int) rv)
|--
  “ (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + (0 : Int))) (((B * qv) + (0 : Int))))))) ” &&
  “ (B ≠ (0 : Int)) ” &&
  “ (A = ((qv_2 * B) + rv_2)) ” &&
  “ ((Zabs (rv_2)) < (Zabs (B))) ” &&
  “ (rv_2 = (0 : Int)) ” &&
  “ (mpz_div_qr_math 2 A B qv rv) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 <= 1) ” &&
  “ (mpz_div_qr_ret_ok retval_3 rv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap_2))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr_2))
  ** (store_Z a ((qv_2 * B) + (0 : Int)))
  ** (store_Z b B)
  ** (optional_store_Z (0 : Int) rv)

noncomputable def test_mpz_div_identity_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) (size : Int) (cap : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) (ptr_2 : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + rv_2)) (((B * qv) + rv_2))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A)) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap_2))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr_2))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a ((qv_2 * B) + rv_2))
  ** (store_Z b B)
  ** (optional_store_Z (0 : Int) rv)
|--
  “ (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + rv_2)) (((B * qv) + rv_2)))))) ” &&
  “ (B ≠ (0 : Int)) ” &&
  “ (A = ((qv_2 * B) + rv_2)) ” &&
  “ ((Zabs (rv_2)) < (Zabs (B))) ” &&
  “ (same_sign rv_2 A) ” &&
  “ (mpz_div_qr_math 2 A B qv rv) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 <= 1) ” &&
  “ (mpz_div_qr_ret_ok retval_3 rv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval_2) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap_2))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr_2))
  ** (store_Z a ((qv_2 * B) + rv_2))
  ** (store_Z b B)
  ** (optional_store_Z (0 : Int) rv)

noncomputable def test_mpz_div_identity_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + (0 : Int))) (((B * qv) + (0 : Int)))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = (0 : Int))) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a ((qv_2 * B) + (0 : Int)))
  ** (store_Z b B)
  ** (optional_store_Z (0 : Int) rv)
|--
  “ (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + (0 : Int))) (((B * qv) + (0 : Int))))))) ” &&
  “ (B ≠ (0 : Int)) ” &&
  “ (A = ((qv_2 * B) + rv_2)) ” &&
  “ ((Zabs (rv_2)) < (Zabs (B))) ” &&
  “ (rv_2 = (0 : Int)) ” &&
  “ (mpz_div_qr_math 2 A B qv rv) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 <= 1) ” &&
  “ (mpz_div_qr_ret_ok retval_3 rv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a ((qv_2 * B) + (0 : Int)))
  ** (store_Z b B)
  ** (optional_store_Z (0 : Int) rv)

noncomputable def test_mpz_div_identity_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (A : Int) (B : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (qv : Int) (rv : Int) (qv_2 : Int) (rv_2 : Int) (retval_4 : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + rv_2)) (((B * qv) + rv_2))))))) (PreH2 : (B ≠ (0 : Int))) (PreH3 : (A = ((qv_2 * B) + rv_2))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A)) (PreH6 : (mpz_div_qr_math 2 A B qv rv)) (PreH7 : ((0 : Int) <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv)) (PreH10 : (retval_2 ≠ (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (B ≠ (0 : Int))) ,
  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a ((qv_2 * B) + rv_2))
  ** (store_Z b B)
  ** (optional_store_Z (0 : Int) rv)
|--
  “ (retval_4 = ( Bool.toInt  (( BEq.beq  (((qv_2 * B) + rv_2)) (((B * qv) + rv_2)))))) ” &&
  “ (B ≠ (0 : Int)) ” &&
  “ (A = ((qv_2 * B) + rv_2)) ” &&
  “ ((Zabs (rv_2)) < (Zabs (B))) ” &&
  “ (same_sign rv_2 A) ” &&
  “ (mpz_div_qr_math 2 A B qv rv) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 <= 1) ” &&
  “ (mpz_div_qr_ret_ok retval_3 rv) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (B ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((retval) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a ((qv_2 * B) + rv_2))
  ** (store_Z b B)
  ** (optional_store_Z (0 : Int) rv)

noncomputable def test_mpz_div_identity_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
  TT && emp 
|--
  (optional_store_Z (0 : Int) (0 : Int))
) ∨
(
  TT && emp 
|--
  (optional_store_Z (0 : Int) (0 : Int))
)

noncomputable def test_mpz_div_identity_which_implies_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT && emp 
|--
  (optional_store_Z (0 : Int) (0 : Int))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_check_mpz_div_identity_safety_wit_1 : check_mpz_div_identity_safety_wit_1 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_safety_wit_2 : check_mpz_div_identity_safety_wit_2 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_safety_wit_3 : check_mpz_div_identity_safety_wit_3 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_safety_wit_4 : check_mpz_div_identity_safety_wit_4 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_safety_wit_5 : check_mpz_div_identity_safety_wit_5 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_safety_wit_6 : check_mpz_div_identity_safety_wit_6 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_partial_solve_wit_1 : check_mpz_div_identity_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_partial_solve_wit_2 : check_mpz_div_identity_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_partial_solve_wit_3 : check_mpz_div_identity_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_partial_solve_wit_4 : check_mpz_div_identity_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_partial_solve_wit_5 : check_mpz_div_identity_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_partial_solve_wit_6 : check_mpz_div_identity_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_partial_solve_wit_7 : check_mpz_div_identity_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_partial_solve_wit_8 : check_mpz_div_identity_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_partial_solve_wit_9 : check_mpz_div_identity_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_partial_solve_wit_10 : check_mpz_div_identity_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_partial_solve_wit_11 : check_mpz_div_identity_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_safety_wit_1 : test_mpz_div_identity_safety_wit_1 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_safety_wit_2 : test_mpz_div_identity_safety_wit_2 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_1 : test_mpz_div_identity_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_2 : test_mpz_div_identity_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_3 : test_mpz_div_identity_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_4 : test_mpz_div_identity_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_5 : test_mpz_div_identity_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_6 : test_mpz_div_identity_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_7 : test_mpz_div_identity_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_8 : test_mpz_div_identity_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_9 : test_mpz_div_identity_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_10 : test_mpz_div_identity_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_11 : test_mpz_div_identity_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_12 : test_mpz_div_identity_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_13 : test_mpz_div_identity_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_14 : test_mpz_div_identity_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_15 : test_mpz_div_identity_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_16 : test_mpz_div_identity_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_17 : test_mpz_div_identity_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_partial_solve_wit_18 : test_mpz_div_identity_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_return_wit_1 : check_mpz_div_identity_return_wit_1 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_return_wit_2 : check_mpz_div_identity_return_wit_2 (programVariables := programVariables)
  proof_of_check_mpz_div_identity_return_wit_3 : check_mpz_div_identity_return_wit_3 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_return_wit_1 : test_mpz_div_identity_return_wit_1 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_return_wit_2 : test_mpz_div_identity_return_wit_2 (programVariables := programVariables)
  proof_of_test_mpz_div_identity_which_implies_wit_1 : test_mpz_div_identity_which_implies_wit_1 (programVariables := programVariables)

end SimpleC.EE.test_code_verify.test_mpz_div_identity_goal
