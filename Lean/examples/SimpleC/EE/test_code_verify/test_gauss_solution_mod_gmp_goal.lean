import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.test_code_verify.gmp_ownership_model
import SimpleC.EE.test_code_verify.gmp_matrix_model
import AUXLib.Prime

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model SimpleC.EE.test_code_verify.gmp_matrix_model SimpleC.EE.test_code_verify.gmp_ownership_model
open scoped SimpleC SimpleC.SL.SAC CoqZ

local instance : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

private noncomputable abbrev charArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray
private noncomputable abbrev charArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray2
private noncomputable abbrev charArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray3
private noncomputable abbrev charPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharPtrArray2
private noncomputable abbrev ucharArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray
private noncomputable abbrev ucharArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray2
private noncomputable abbrev ucharArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray3
private noncomputable abbrev ucharPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharPtrArray2
private noncomputable abbrev shortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray
private noncomputable abbrev shortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray2
private noncomputable abbrev shortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray3
private noncomputable abbrev shortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortPtrArray2
private noncomputable abbrev ushortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray
private noncomputable abbrev ushortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray2
private noncomputable abbrev ushortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray3
private noncomputable abbrev ushortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortPtrArray2
private noncomputable abbrev intArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray
private noncomputable abbrev intArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray2
private noncomputable abbrev intArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray3
private noncomputable abbrev intPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntPtrArray2
private noncomputable abbrev uintArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray
private noncomputable abbrev uintArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray2
private noncomputable abbrev uintArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray3
private noncomputable abbrev uintPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntPtrArray2
private noncomputable abbrev int64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array
private noncomputable abbrev int64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array2
private noncomputable abbrev int64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array3
private noncomputable abbrev int64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64PtrArray2
private noncomputable abbrev uint64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array
private noncomputable abbrev uint64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array2
private noncomputable abbrev uint64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array3
private noncomputable abbrev uint64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64PtrArray2
private noncomputable abbrev boolArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray
private noncomputable abbrev boolArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray2
private noncomputable abbrev boolArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray3
private noncomputable abbrev int128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array
private noncomputable abbrev int128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array2
private noncomputable abbrev int128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array3
private noncomputable abbrev uint128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array
private noncomputable abbrev uint128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array2
private noncomputable abbrev uint128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array3
private noncomputable abbrev floatArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray
private noncomputable abbrev floatArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray2
private noncomputable abbrev floatArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray3
private noncomputable abbrev doubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray
private noncomputable abbrev doubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray2
private noncomputable abbrev doubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray3
private noncomputable abbrev longDoubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray
private noncomputable abbrev longDoubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray3
private noncomputable abbrev ptrArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray
private noncomputable abbrev ptrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray2
private noncomputable abbrev ptrArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray3
private noncomputable abbrev ptrPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrPtrArray2
private noncomputable abbrev store_string := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_string

private noncomputable abbrev store_stringLit := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_stringLit

noncomputable def test_gauss_solution_mod_gmp_safety_wit_1 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : (aug ≠ (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (2 <= zp)) (PreH6 : ( AUXLib.Prime.prime  zp)) (PreH7 : ((0 : Int) <= (n * (n + 1)))) (PreH8 : ((n * (n + 1)) <= INT_MAX)) (PreH9 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH11 : (rep_matrix l n (n + 1) M0)) (PreH12 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_2 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (aug ≠ (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 256)) (PreH6 : (2 <= zp)) (PreH7 : ( AUXLib.Prime.prime  zp)) (PreH8 : ((0 : Int) <= (n * (n + 1)))) (PreH9 : ((n * (n + 1)) <= INT_MAX)) (PreH10 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : (rep_matrix l n (n + 1) M0)) (PreH13 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_3 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (aug ≠ (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 256)) (PreH6 : (2 <= zp)) (PreH7 : ( AUXLib.Prime.prime  zp)) (PreH8 : ((0 : Int) <= (n * (n + 1)))) (PreH9 : ((n * (n + 1)) <= INT_MAX)) (PreH10 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : (rep_matrix l n (n + 1) M0)) (PreH13 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "work" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_4 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (aug ≠ (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 256)) (PreH6 : (2 <= zp)) (PreH7 : ( AUXLib.Prime.prime  zp)) (PreH8 : ((0 : Int) <= (n * (n + 1)))) (PreH9 : ((n * (n + 1)) <= INT_MAX)) (PreH10 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : (rep_matrix l n (n + 1) M0)) (PreH13 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "work" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_5 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) ,
forall (PreH1 : ((n * (n + 1)) = (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : (p ≠ (0 : Int))) (PreH5 : (aug ≠ (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : ( AUXLib.Prime.prime  zp)) (PreH10 : ((0 : Int) <= (n * (n + 1)))) (PreH11 : ((n * (n + 1)) <= INT_MAX)) (PreH12 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix l n (n + 1) M0)) (PreH15 : (mat_mod zp n (n + 1) M0)) ,
  (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ False ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_6 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) ,
forall (PreH1 : ((n * (n + 1)) > (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : (p ≠ (0 : Int))) (PreH5 : (aug ≠ (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : ( AUXLib.Prime.prime  zp)) (PreH10 : ((0 : Int) <= (n * (n + 1)))) (PreH11 : ((n * (n + 1)) <= INT_MAX)) (PreH12 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix l n (n + 1) M0)) (PreH15 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "x" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_7 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) ,
forall (PreH1 : ((n * 1) = (0 : Int))) (PreH2 : (retval_2 = (0 : Int))) (PreH3 : (((@Zlength Int) (entries)) = (n * 1))) (PreH4 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH5 : ((n * (n + 1)) > (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (n ≠ (0 : Int))) (PreH8 : (p ≠ (0 : Int))) (PreH9 : (aug ≠ (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) <= (n * (n + 1)))) (PreH15 : ((n * (n + 1)) <= INT_MAX)) (PreH16 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH17 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH18 : (rep_matrix l n (n + 1) M0)) (PreH19 : (mat_mod zp n (n + 1) M0)) ,
  (mpz_array retval_2 (n * 1) entries)
  ** ((( &( "x" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ False ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_8 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (entries_2 : (List Int)) ,
forall (PreH1 : ((n * 1) > (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (((@Zlength Int) (entries)) = (n * 1))) (PreH4 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH5 : ((n * (n + 1)) > (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (n ≠ (0 : Int))) (PreH8 : (p ≠ (0 : Int))) (PreH9 : (aug ≠ (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) <= (n * (n + 1)))) (PreH15 : ((n * (n + 1)) <= INT_MAX)) (PreH16 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH17 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH18 : (rep_matrix l n (n + 1) M0)) (PreH19 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "result" ) )) # Bool |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 n entries_2)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_9 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) ,
forall (PreH1 : (rep_matrix l2 n (n + 1) M2)) (PreH2 : (retval_3 = (0 : Int))) (PreH3 : ((n * 1) > (0 : Int))) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (((@Zlength Int) (entries)) = (n * 1))) (PreH6 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH7 : ((n * (n + 1)) > (0 : Int))) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : (n ≠ (0 : Int))) (PreH10 : (p ≠ (0 : Int))) (PreH11 : (aug ≠ (0 : Int))) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : ( AUXLib.Prime.prime  zp)) (PreH16 : ((0 : Int) <= (n * (n + 1)))) (PreH17 : ((n * (n + 1)) <= INT_MAX)) (PreH18 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH19 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH20 : (rep_matrix l n (n + 1) M0)) (PreH21 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** (mpz_array retval_2 n lx2)
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array aug (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_10 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) ,
forall (PreH1 : (rep_matrix l2 n (n + 1) M2)) (PreH2 : (retval_3 = 1)) (PreH3 : (rep_vector lx2 n X)) (PreH4 : (gauss_success zp n M0 X)) (PreH5 : ((n * 1) > (0 : Int))) (PreH6 : (retval_2 ≠ (0 : Int))) (PreH7 : (((@Zlength Int) (entries)) = (n * 1))) (PreH8 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH9 : ((n * (n + 1)) > (0 : Int))) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (n ≠ (0 : Int))) (PreH12 : (p ≠ (0 : Int))) (PreH13 : (aug ≠ (0 : Int))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : ( AUXLib.Prime.prime  zp)) (PreH18 : ((0 : Int) <= (n * (n + 1)))) (PreH19 : ((n * (n + 1)) <= INT_MAX)) (PreH20 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH21 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH22 : (rep_matrix l n (n + 1) M0)) (PreH23 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** (mpz_array retval_2 n lx2)
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array aug (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_11 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (rep_matrix l2 n (n + 1) M2)) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : ((n * 1) > (0 : Int))) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (((@Zlength Int) (entries)) = (n * 1))) (PreH7 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH8 : ((n * (n + 1)) > (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (n ≠ (0 : Int))) (PreH11 : (p ≠ (0 : Int))) (PreH12 : (aug ≠ (0 : Int))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : ( AUXLib.Prime.prime  zp)) (PreH17 : ((0 : Int) <= (n * (n + 1)))) (PreH18 : ((n * (n + 1)) <= INT_MAX)) (PreH19 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1) M0)) (PreH22 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** (mpz_array retval_2 n lx2)
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array aug (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ False ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_12 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (rep_matrix l2 n (n + 1) M2)) (PreH3 : (retval_3 = 1)) (PreH4 : (rep_vector lx2 n X)) (PreH5 : (gauss_success zp n M0 X)) (PreH6 : ((n * 1) > (0 : Int))) (PreH7 : (retval_2 ≠ (0 : Int))) (PreH8 : (((@Zlength Int) (entries)) = (n * 1))) (PreH9 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH10 : ((n * (n + 1)) > (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (n ≠ (0 : Int))) (PreH13 : (p ≠ (0 : Int))) (PreH14 : (aug ≠ (0 : Int))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 256)) (PreH17 : (2 <= zp)) (PreH18 : ( AUXLib.Prime.prime  zp)) (PreH19 : ((0 : Int) <= (n * (n + 1)))) (PreH20 : ((n * (n + 1)) <= INT_MAX)) (PreH21 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH22 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH23 : (rep_matrix l n (n + 1) M0)) (PreH24 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** (mpz_array retval_2 n lx2)
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array aug (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ False ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_13 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X)) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_14 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_4 = (0 : Int))) (PreH2 : ¬((aug_solution_mod zp n M0 X))) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_15 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (X : vector) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (rep_matrix l2 n (n + 1) M2)) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : ((n * 1) > (0 : Int))) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (((@Zlength Int) (entries)) = (n * 1))) (PreH7 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH8 : ((n * (n + 1)) > (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (n ≠ (0 : Int))) (PreH11 : (p ≠ (0 : Int))) (PreH12 : (aug ≠ (0 : Int))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : ( AUXLib.Prime.prime  zp)) (PreH17 : ((0 : Int) <= (n * (n + 1)))) (PreH18 : ((n * (n + 1)) <= INT_MAX)) (PreH19 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1) M0)) (PreH22 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** (mpz_array aug (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_16 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X)) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_17 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X)) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_18 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = (0 : Int))) (PreH2 : ¬((aug_solution_mod zp n M0 X))) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_19 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = (0 : Int))) (PreH2 : ¬((aug_solution_mod zp n M0 X))) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_20 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (X : vector) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (rep_matrix l2 n (n + 1) M2)) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : ((n * 1) > (0 : Int))) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (((@Zlength Int) (entries)) = (n * 1))) (PreH7 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH8 : ((n * (n + 1)) > (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (n ≠ (0 : Int))) (PreH11 : (p ≠ (0 : Int))) (PreH12 : (aug ≠ (0 : Int))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : ( AUXLib.Prime.prime  zp)) (PreH17 : ((0 : Int) <= (n * (n + 1)))) (PreH18 : ((n * (n + 1)) <= INT_MAX)) (PreH19 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1) M0)) (PreH22 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** (mpz_array aug (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def test_gauss_solution_mod_gmp_safety_wit_21 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (X : vector) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (rep_matrix l2 n (n + 1) M2)) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : ((n * 1) > (0 : Int))) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (((@Zlength Int) (entries)) = (n * 1))) (PreH7 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH8 : ((n * (n + 1)) > (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (n ≠ (0 : Int))) (PreH11 : (p ≠ (0 : Int))) (PreH12 : (aug ≠ (0 : Int))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : ( AUXLib.Prime.prime  zp)) (PreH17 : ((0 : Int) <= (n * (n + 1)))) (PreH18 : ((n * (n + 1)) <= INT_MAX)) (PreH19 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1) M0)) (PreH22 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** (mpz_array aug (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_gauss_solution_mod_gmp_return_wit_1 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X)) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
|--
  EX X_2 : vector,
  “ (retval_4 = 1) ” &&
  “ (gauss_success zp n M0 X_2) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)

noncomputable def test_gauss_solution_mod_gmp_return_wit_2 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = (0 : Int))) (PreH2 : ¬((aug_solution_mod zp n M0 X))) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
|--
  “ (retval_4 = (0 : Int)) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)

noncomputable def test_gauss_solution_mod_gmp_return_wit_3 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (X : vector) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (rep_matrix l2 n (n + 1) M2)) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : ((n * 1) > (0 : Int))) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (((@Zlength Int) (entries)) = (n * 1))) (PreH7 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH8 : ((n * (n + 1)) > (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (n ≠ (0 : Int))) (PreH11 : (p ≠ (0 : Int))) (PreH12 : (aug ≠ (0 : Int))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : ( AUXLib.Prime.prime  zp)) (PreH17 : ((0 : Int) <= (n * (n + 1)))) (PreH18 : ((n * (n + 1)) <= INT_MAX)) (PreH19 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1) M0)) (PreH22 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
|--
  “ ((0 : Int) = (0 : Int)) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)

noncomputable def test_gauss_solution_mod_gmp_return_wit_4 : Prop :=
  (
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (aug ≠ (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 256)) (PreH6 : (2 <= zp)) (PreH7 : ( AUXLib.Prime.prime  zp)) (PreH8 : ((0 : Int) <= (n * (n + 1)))) (PreH9 : ((n * (n + 1)) <= INT_MAX)) (PreH10 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : (rep_matrix l n (n + 1) M0)) (PreH13 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
|--
  EX X : vector,
  “ (1 = 1) ” &&
  “ (gauss_success zp n M0 X) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
) ∨
(
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (aug ≠ (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 256)) (PreH6 : (2 <= zp)) (PreH7 : ( AUXLib.Prime.prime  zp)) (PreH8 : ((0 : Int) <= (n * (n + 1)))) (PreH9 : ((n * (n + 1)) <= INT_MAX)) (PreH10 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : (rep_matrix l n (n + 1) M0)) (PreH13 : (mat_mod zp n (n + 1) M0)) ,
  TT && emp 
|--
  EX X : vector,
  “ (gauss_success zp (0 : Int) M0 X) ”
  &&  emp
)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_1 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (p ≠ (0 : Int))) (PreH3 : (aug ≠ (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 256)) (PreH6 : (2 <= zp)) (PreH7 : ( AUXLib.Prime.prime  zp)) (PreH8 : ((0 : Int) <= (n * (n + 1)))) (PreH9 : ((n * (n + 1)) <= INT_MAX)) (PreH10 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : (rep_matrix l n (n + 1) M0)) (PreH13 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
|--
  “ (n = n) ” &&
  “ ((n + 1) = (n + 1)) ” &&
  “ (aug = aug) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((n * (n + 1)) > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (mpz_array aug (n * (n + 1)) l)
  ** (store_Z p zp)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_2_pure : Prop :=
  (
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) ,
forall (PreH1 : ((n * (n + 1)) > (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : (p ≠ (0 : Int))) (PreH5 : (aug ≠ (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : ( AUXLib.Prime.prime  zp)) (PreH10 : ((0 : Int) <= (n * (n + 1)))) (PreH11 : ((n * (n + 1)) <= INT_MAX)) (PreH12 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix l n (n + 1) M0)) (PreH15 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "x" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
) ∨
(
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : ((n * (n + 1)) > (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (n ≠ (0 : Int))) (PreH6 : (p ≠ (0 : Int))) (PreH7 : (aug ≠ (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : ( AUXLib.Prime.prime  zp)) (PreH12 : ((0 : Int) <= (n * (n + 1)))) (PreH13 : ((n * (n + 1)) <= INT_MAX)) (PreH14 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : (rep_matrix l n (n + 1) M0)) (PreH17 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "x" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_2_pure_split_goal_1 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : ((n * (n + 1)) > (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (n ≠ (0 : Int))) (PreH6 : (p ≠ (0 : Int))) (PreH7 : (aug ≠ (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : ( AUXLib.Prime.prime  zp)) (PreH12 : ((0 : Int) <= (n * (n + 1)))) (PreH13 : ((n * (n + 1)) <= INT_MAX)) (PreH14 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : (rep_matrix l n (n + 1) M0)) (PreH17 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "x" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_2_aux : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) ,
forall (PreH1 : ((n * (n + 1)) > (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : (p ≠ (0 : Int))) (PreH5 : (aug ≠ (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : ( AUXLib.Prime.prime  zp)) (PreH10 : ((0 : Int) <= (n * (n + 1)))) (PreH11 : ((n * (n + 1)) <= INT_MAX)) (PreH12 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix l n (n + 1) M0)) (PreH15 : (mat_mod zp n (n + 1) M0)) ,
  (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** (store_Z p zp)
|--
  “ (n = n) ” &&
  “ (1 = 1) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= INT_MAX) ” &&
  “ ((n * 1) <= INT_MAX) ” &&
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** (store_Z p zp)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_2 : Prop := test_gauss_solution_mod_gmp_partial_solve_wit_2_pure -> test_gauss_solution_mod_gmp_partial_solve_wit_2_aux

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_3 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) ,
forall (PreH1 : ((n * 1) > (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (((@Zlength Int) (entries)) = (n * 1))) (PreH4 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH5 : ((n * (n + 1)) > (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (n ≠ (0 : Int))) (PreH8 : (p ≠ (0 : Int))) (PreH9 : (aug ≠ (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) <= (n * (n + 1)))) (PreH15 : ((n * (n + 1)) <= INT_MAX)) (PreH16 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH17 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH18 : (rep_matrix l n (n + 1) M0)) (PreH19 : (mat_mod zp n (n + 1) M0)) ,
  (mpz_array retval_2 (n * 1) entries)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** (store_Z p zp)
|--
  “ ((n * 1) > (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (n * 1)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (mpz_array retval_2 (n * 1) entries)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** (store_Z p zp)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_4_pure : Prop :=
  (
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (entries_2 : (List Int)) ,
forall (PreH1 : ((n * 1) > (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (((@Zlength Int) (entries)) = (n * 1))) (PreH4 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH5 : ((n * (n + 1)) > (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (n ≠ (0 : Int))) (PreH8 : (p ≠ (0 : Int))) (PreH9 : (aug ≠ (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) <= (n * (n + 1)))) (PreH15 : ((n * (n + 1)) <= INT_MAX)) (PreH16 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH17 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH18 : (rep_matrix l n (n + 1) M0)) (PreH19 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 n entries_2)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ (((@Zlength Int) (entries_2)) = n) ” &&
  “ (retval ≠ retval_2) ”
) ∨
(
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (entries_2 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= 1)) (PreH2 : ((0 : Int) >= (0 : Int))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : ((n * 1) > (0 : Int))) (PreH6 : (retval_2 ≠ (0 : Int))) (PreH7 : (((@Zlength Int) (entries)) = (n * 1))) (PreH8 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH9 : ((n * (n + 1)) > (0 : Int))) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (n ≠ (0 : Int))) (PreH12 : (p ≠ (0 : Int))) (PreH13 : (aug ≠ (0 : Int))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : ( AUXLib.Prime.prime  zp)) (PreH18 : ((0 : Int) <= (n * (n + 1)))) (PreH19 : ((n * (n + 1)) <= INT_MAX)) (PreH20 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH21 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH22 : (rep_matrix l n (n + 1) M0)) (PreH23 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 n entries_2)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ (retval ≠ retval_2) ” &&
  “ (((@Zlength Int) (entries_2)) = n) ”
)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_4_pure_split_goal_1 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (entries_2 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= 1)) (PreH2 : ((0 : Int) >= (0 : Int))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : ((n * 1) > (0 : Int))) (PreH6 : (retval_2 ≠ (0 : Int))) (PreH7 : (((@Zlength Int) (entries)) = (n * 1))) (PreH8 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH9 : ((n * (n + 1)) > (0 : Int))) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (n ≠ (0 : Int))) (PreH12 : (p ≠ (0 : Int))) (PreH13 : (aug ≠ (0 : Int))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : ( AUXLib.Prime.prime  zp)) (PreH18 : ((0 : Int) <= (n * (n + 1)))) (PreH19 : ((n * (n + 1)) <= INT_MAX)) (PreH20 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH21 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH22 : (rep_matrix l n (n + 1) M0)) (PreH23 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 n entries_2)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ (retval ≠ retval_2) ”

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_4_pure_split_goal_2 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (entries_2 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= 1)) (PreH2 : ((0 : Int) >= (0 : Int))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : ((n * 1) > (0 : Int))) (PreH6 : (retval_2 ≠ (0 : Int))) (PreH7 : (((@Zlength Int) (entries)) = (n * 1))) (PreH8 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH9 : ((n * (n + 1)) > (0 : Int))) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (n ≠ (0 : Int))) (PreH12 : (p ≠ (0 : Int))) (PreH13 : (aug ≠ (0 : Int))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : ( AUXLib.Prime.prime  zp)) (PreH18 : ((0 : Int) <= (n * (n + 1)))) (PreH19 : ((n * (n + 1)) <= INT_MAX)) (PreH20 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH21 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH22 : (rep_matrix l n (n + 1) M0)) (PreH23 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 n entries_2)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** (store_Z p zp)
|--
  “ (((@Zlength Int) (entries_2)) = n) ”

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_4_aux : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (entries_2 : (List Int)) ,
forall (PreH1 : ((n * 1) > (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (((@Zlength Int) (entries)) = (n * 1))) (PreH4 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH5 : ((n * (n + 1)) > (0 : Int))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (n ≠ (0 : Int))) (PreH8 : (p ≠ (0 : Int))) (PreH9 : (aug ≠ (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : ( AUXLib.Prime.prime  zp)) (PreH14 : ((0 : Int) <= (n * (n + 1)))) (PreH15 : ((n * (n + 1)) <= INT_MAX)) (PreH16 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH17 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH18 : (rep_matrix l n (n + 1) M0)) (PreH19 : (mat_mod zp n (n + 1) M0)) ,
  (mpz_array retval_2 n entries_2)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l)
  ** (store_Z p zp)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (retval ≠ retval_2) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((@Zlength Int) (entries_2)) = n) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ” &&
  “ ((n * 1) > (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (n * 1)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l)
  ** (mpz_array retval_2 n entries_2)
  ** (mpz_array aug (n * (n + 1)) l)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_4 : Prop := test_gauss_solution_mod_gmp_partial_solve_wit_4_pure -> test_gauss_solution_mod_gmp_partial_solve_wit_4_aux

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_5 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) ,
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (rep_matrix l2 n (n + 1) M2)) (PreH3 : (retval_3 = 1)) (PreH4 : (rep_vector lx2 n X)) (PreH5 : (gauss_success zp n M0 X)) (PreH6 : ((n * 1) > (0 : Int))) (PreH7 : (retval_2 ≠ (0 : Int))) (PreH8 : (((@Zlength Int) (entries)) = (n * 1))) (PreH9 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH10 : ((n * (n + 1)) > (0 : Int))) (PreH11 : (retval ≠ (0 : Int))) (PreH12 : (n ≠ (0 : Int))) (PreH13 : (p ≠ (0 : Int))) (PreH14 : (aug ≠ (0 : Int))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 256)) (PreH17 : (2 <= zp)) (PreH18 : ( AUXLib.Prime.prime  zp)) (PreH19 : ((0 : Int) <= (n * (n + 1)))) (PreH20 : ((n * (n + 1)) <= INT_MAX)) (PreH21 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH22 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH23 : (rep_matrix l n (n + 1) M0)) (PreH24 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** (mpz_array retval_2 n lx2)
  ** (mpz_array aug (n * (n + 1)) l)
|--
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < zp) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (retval_2 ≠ (0 : Int))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ” &&
  “ (rep_vector lx2 n X) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (rep_matrix l2 n (n + 1) M2) ” &&
  “ (retval_3 = 1) ” &&
  “ (rep_vector lx2 n X) ” &&
  “ (gauss_success zp n M0 X) ” &&
  “ ((n * 1) > (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (n * 1)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval_2 n lx2)
  ** (mpz_array retval (n * (n + 1)) l2)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_6 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (rep_matrix l2 n (n + 1) M2)) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : ((n * 1) > (0 : Int))) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (((@Zlength Int) (entries)) = (n * 1))) (PreH7 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH8 : ((n * (n + 1)) > (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (n ≠ (0 : Int))) (PreH11 : (p ≠ (0 : Int))) (PreH12 : (aug ≠ (0 : Int))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : ( AUXLib.Prime.prime  zp)) (PreH17 : ((0 : Int) <= (n * (n + 1)))) (PreH18 : ((n * (n + 1)) <= INT_MAX)) (PreH19 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1) M0)) (PreH22 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** (mpz_array retval_2 n lx2)
  ** (mpz_array aug (n * (n + 1)) l)
|--
  “ (retval_3 = (0 : Int)) ” &&
  “ (rep_matrix l2 n (n + 1) M2) ” &&
  “ (retval_3 = (0 : Int)) ” &&
  “ ((n * 1) > (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (n * 1)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (mpz_array retval_2 n lx2)
  ** (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** (mpz_array aug (n * (n + 1)) l)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_7 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = (0 : Int))) (PreH2 : ¬((aug_solution_mod zp n M0 X))) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval_2 n lx2)
  ** (mpz_array retval (n * (n + 1)) l2)
|--
  “ (retval_4 = (0 : Int)) ” &&
  “ ¬((aug_solution_mod zp n M0 X)) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ” &&
  “ (rep_vector lx2 n X) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (rep_matrix l2 n (n + 1) M2) ” &&
  “ (retval_3 = 1) ” &&
  “ (rep_vector lx2 n X) ” &&
  “ (gauss_success zp n M0 X) ” &&
  “ ((n * 1) > (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (n * 1)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (mpz_array retval_2 n lx2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_8 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X)) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval_2 n lx2)
  ** (mpz_array retval (n * (n + 1)) l2)
|--
  “ (retval_4 = 1) ” &&
  “ (aug_solution_mod zp n M0 X) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ” &&
  “ (rep_vector lx2 n X) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (rep_matrix l2 n (n + 1) M2) ” &&
  “ (retval_3 = 1) ” &&
  “ (rep_vector lx2 n X) ” &&
  “ (gauss_success zp n M0 X) ” &&
  “ ((n * 1) > (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (n * 1)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (mpz_array retval_2 n lx2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_9_pure : Prop :=
  (
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X)) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
) ∨
(
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_4 <= 1)) (PreH2 : (retval_4 >= (0 : Int))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_4 = 1)) (PreH6 : (aug_solution_mod zp n M0 X)) (PreH7 : (rep_matrix l n (n + 1) M0)) (PreH8 : (mat_mod zp n (n + 1) M0)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (rep_matrix l2 n (n + 1) M2)) (PreH12 : (retval_3 = 1)) (PreH13 : (rep_vector lx2 n X)) (PreH14 : (gauss_success zp n M0 X)) (PreH15 : ((n * 1) > (0 : Int))) (PreH16 : (retval_2 ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (entries)) = (n * 1))) (PreH18 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH19 : ((n * (n + 1)) > (0 : Int))) (PreH20 : (retval ≠ (0 : Int))) (PreH21 : (n ≠ (0 : Int))) (PreH22 : (p ≠ (0 : Int))) (PreH23 : (aug ≠ (0 : Int))) (PreH24 : ((0 : Int) <= n)) (PreH25 : (n <= 256)) (PreH26 : (2 <= zp)) (PreH27 : ( AUXLib.Prime.prime  zp)) (PreH28 : ((0 : Int) <= (n * (n + 1)))) (PreH29 : ((n * (n + 1)) <= INT_MAX)) (PreH30 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH31 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH32 : (rep_matrix l n (n + 1) M0)) (PreH33 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_9_pure_split_goal_1 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_4 <= 1)) (PreH2 : (retval_4 >= (0 : Int))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_4 = 1)) (PreH6 : (aug_solution_mod zp n M0 X)) (PreH7 : (rep_matrix l n (n + 1) M0)) (PreH8 : (mat_mod zp n (n + 1) M0)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (rep_matrix l2 n (n + 1) M2)) (PreH12 : (retval_3 = 1)) (PreH13 : (rep_vector lx2 n X)) (PreH14 : (gauss_success zp n M0 X)) (PreH15 : ((n * 1) > (0 : Int))) (PreH16 : (retval_2 ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (entries)) = (n * 1))) (PreH18 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH19 : ((n * (n + 1)) > (0 : Int))) (PreH20 : (retval ≠ (0 : Int))) (PreH21 : (n ≠ (0 : Int))) (PreH22 : (p ≠ (0 : Int))) (PreH23 : (aug ≠ (0 : Int))) (PreH24 : ((0 : Int) <= n)) (PreH25 : (n <= 256)) (PreH26 : (2 <= zp)) (PreH27 : ( AUXLib.Prime.prime  zp)) (PreH28 : ((0 : Int) <= (n * (n + 1)))) (PreH29 : ((n * (n + 1)) <= INT_MAX)) (PreH30 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH31 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH32 : (rep_matrix l n (n + 1) M0)) (PreH33 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_9_aux : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X)) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= INT_MAX) ” &&
  “ ((n * 1) <= INT_MAX) ” &&
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((n * 1) > (0 : Int)) -> (retval_2 ≠ (0 : Int))) ” &&
  “ (retval_4 = 1) ” &&
  “ (aug_solution_mod zp n M0 X) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ” &&
  “ (rep_vector lx2 n X) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (rep_matrix l2 n (n + 1) M2) ” &&
  “ (retval_3 = 1) ” &&
  “ (rep_vector lx2 n X) ” &&
  “ (gauss_success zp n M0 X) ” &&
  “ ((n * 1) > (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (n * 1)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_9 : Prop := test_gauss_solution_mod_gmp_partial_solve_wit_9_pure -> test_gauss_solution_mod_gmp_partial_solve_wit_9_aux

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_10_pure : Prop :=
  (
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_4 = (0 : Int))) (PreH2 : ¬((aug_solution_mod zp n M0 X))) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
) ∨
(
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_4 <= 1)) (PreH2 : (retval_4 >= (0 : Int))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_4 = (0 : Int))) (PreH6 : ¬((aug_solution_mod zp n M0 X))) (PreH7 : (rep_matrix l n (n + 1) M0)) (PreH8 : (mat_mod zp n (n + 1) M0)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (rep_matrix l2 n (n + 1) M2)) (PreH12 : (retval_3 = 1)) (PreH13 : (rep_vector lx2 n X)) (PreH14 : (gauss_success zp n M0 X)) (PreH15 : ((n * 1) > (0 : Int))) (PreH16 : (retval_2 ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (entries)) = (n * 1))) (PreH18 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH19 : ((n * (n + 1)) > (0 : Int))) (PreH20 : (retval ≠ (0 : Int))) (PreH21 : (n ≠ (0 : Int))) (PreH22 : (p ≠ (0 : Int))) (PreH23 : (aug ≠ (0 : Int))) (PreH24 : ((0 : Int) <= n)) (PreH25 : (n <= 256)) (PreH26 : (2 <= zp)) (PreH27 : ( AUXLib.Prime.prime  zp)) (PreH28 : ((0 : Int) <= (n * (n + 1)))) (PreH29 : ((n * (n + 1)) <= INT_MAX)) (PreH30 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH31 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH32 : (rep_matrix l n (n + 1) M0)) (PreH33 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_10_pure_split_goal_1 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_4 <= 1)) (PreH2 : (retval_4 >= (0 : Int))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_4 = (0 : Int))) (PreH6 : ¬((aug_solution_mod zp n M0 X))) (PreH7 : (rep_matrix l n (n + 1) M0)) (PreH8 : (mat_mod zp n (n + 1) M0)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (retval_3 ≠ (0 : Int))) (PreH11 : (rep_matrix l2 n (n + 1) M2)) (PreH12 : (retval_3 = 1)) (PreH13 : (rep_vector lx2 n X)) (PreH14 : (gauss_success zp n M0 X)) (PreH15 : ((n * 1) > (0 : Int))) (PreH16 : (retval_2 ≠ (0 : Int))) (PreH17 : (((@Zlength Int) (entries)) = (n * 1))) (PreH18 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH19 : ((n * (n + 1)) > (0 : Int))) (PreH20 : (retval ≠ (0 : Int))) (PreH21 : (n ≠ (0 : Int))) (PreH22 : (p ≠ (0 : Int))) (PreH23 : (aug ≠ (0 : Int))) (PreH24 : ((0 : Int) <= n)) (PreH25 : (n <= 256)) (PreH26 : (2 <= zp)) (PreH27 : ( AUXLib.Prime.prime  zp)) (PreH28 : ((0 : Int) <= (n * (n + 1)))) (PreH29 : ((n * (n + 1)) <= INT_MAX)) (PreH30 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH31 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH32 : (rep_matrix l n (n + 1) M0)) (PreH33 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> (retval_4))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_10_aux : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_4 = (0 : Int))) (PreH2 : ¬((aug_solution_mod zp n M0 X))) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= INT_MAX) ” &&
  “ ((n * 1) <= INT_MAX) ” &&
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((n * 1) > (0 : Int)) -> (retval_2 ≠ (0 : Int))) ” &&
  “ (retval_4 = (0 : Int)) ” &&
  “ ¬((aug_solution_mod zp n M0 X)) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ” &&
  “ (rep_vector lx2 n X) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (rep_matrix l2 n (n + 1) M2) ” &&
  “ (retval_3 = 1) ” &&
  “ (rep_vector lx2 n X) ” &&
  “ (gauss_success zp n M0 X) ” &&
  “ ((n * 1) > (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (n * 1)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_10 : Prop := test_gauss_solution_mod_gmp_partial_solve_wit_10_pure -> test_gauss_solution_mod_gmp_partial_solve_wit_10_aux

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_11_pure : Prop :=
  (
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (X : vector) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (rep_matrix l2 n (n + 1) M2)) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : ((n * 1) > (0 : Int))) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (((@Zlength Int) (entries)) = (n * 1))) (PreH7 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH8 : ((n * (n + 1)) > (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (n ≠ (0 : Int))) (PreH11 : (p ≠ (0 : Int))) (PreH12 : (aug ≠ (0 : Int))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : ( AUXLib.Prime.prime  zp)) (PreH17 : ((0 : Int) <= (n * (n + 1)))) (PreH18 : ((n * (n + 1)) <= INT_MAX)) (PreH19 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1) M0)) (PreH22 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** (mpz_array aug (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
) ∨
(
forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (X : vector) (entries_2 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= 1)) (PreH2 : ((0 : Int) >= (0 : Int))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_3 = (0 : Int))) (PreH6 : (rep_matrix l2 n (n + 1) M2)) (PreH7 : (retval_3 = (0 : Int))) (PreH8 : ((n * 1) > (0 : Int))) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (((@Zlength Int) (entries)) = (n * 1))) (PreH11 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH12 : ((n * (n + 1)) > (0 : Int))) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (n ≠ (0 : Int))) (PreH15 : (p ≠ (0 : Int))) (PreH16 : (aug ≠ (0 : Int))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : ( AUXLib.Prime.prime  zp)) (PreH21 : ((0 : Int) <= (n * (n + 1)))) (PreH22 : ((n * (n + 1)) <= INT_MAX)) (PreH23 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH24 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH25 : (rep_matrix l n (n + 1) M0)) (PreH26 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** (mpz_array aug (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”
)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_11_pure_split_goal_1 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (X : vector) (entries_2 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= 1)) (PreH2 : ((0 : Int) >= (0 : Int))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_3 = (0 : Int))) (PreH6 : (rep_matrix l2 n (n + 1) M2)) (PreH7 : (retval_3 = (0 : Int))) (PreH8 : ((n * 1) > (0 : Int))) (PreH9 : (retval_2 ≠ (0 : Int))) (PreH10 : (((@Zlength Int) (entries)) = (n * 1))) (PreH11 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH12 : ((n * (n + 1)) > (0 : Int))) (PreH13 : (retval ≠ (0 : Int))) (PreH14 : (n ≠ (0 : Int))) (PreH15 : (p ≠ (0 : Int))) (PreH16 : (aug ≠ (0 : Int))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : ( AUXLib.Prime.prime  zp)) (PreH21 : ((0 : Int) <= (n * (n + 1)))) (PreH22 : ((n * (n + 1)) <= INT_MAX)) (PreH23 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH24 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH25 : (rep_matrix l n (n + 1) M0)) (PreH26 : (mat_mod zp n (n + 1) M0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Ptr |-> (retval_2))
  ** (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** (mpz_array aug (n * (n + 1)) l)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
|--
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ”

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_11_aux : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (X : vector) (entries_2 : (List Int)) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (rep_matrix l2 n (n + 1) M2)) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : ((n * 1) > (0 : Int))) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (((@Zlength Int) (entries)) = (n * 1))) (PreH7 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH8 : ((n * (n + 1)) > (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (n ≠ (0 : Int))) (PreH11 : (p ≠ (0 : Int))) (PreH12 : (aug ≠ (0 : Int))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : ( AUXLib.Prime.prime  zp)) (PreH17 : ((0 : Int) <= (n * (n + 1)))) (PreH18 : ((n * (n + 1)) <= INT_MAX)) (PreH19 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1) M0)) (PreH22 : (mat_mod zp n (n + 1) M0)) ,
  (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** (mpz_array aug (n * (n + 1)) l)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= INT_MAX) ” &&
  “ ((n * 1) <= INT_MAX) ” &&
  “ (((n * 1) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((n * 1) > (0 : Int)) -> (retval_2 ≠ (0 : Int))) ” &&
  “ (retval_3 = (0 : Int)) ” &&
  “ (rep_matrix l2 n (n + 1) M2) ” &&
  “ (retval_3 = (0 : Int)) ” &&
  “ ((n * 1) > (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (n * 1)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (mpz_array retval_2 (n * 1) entries_2)
  ** (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** (mpz_array aug (n * (n + 1)) l)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_11 : Prop := test_gauss_solution_mod_gmp_partial_solve_wit_11_pure -> test_gauss_solution_mod_gmp_partial_solve_wit_11_aux

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_12 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X)) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((n * (n + 1)) > (0 : Int)) -> (retval ≠ (0 : Int))) ” &&
  “ (retval_4 = 1) ” &&
  “ (aug_solution_mod zp n M0 X) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ” &&
  “ (rep_vector lx2 n X) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (rep_matrix l2 n (n + 1) M2) ” &&
  “ (retval_3 = 1) ” &&
  “ (rep_vector lx2 n X) ” &&
  “ (gauss_success zp n M0 X) ” &&
  “ ((n * 1) > (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (n * 1)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (mpz_array retval (n * (n + 1)) l2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_13 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (lx2 : (List Int)) (X : vector) (retval_4 : Int) ,
forall (PreH1 : (retval_4 = (0 : Int))) (PreH2 : ¬((aug_solution_mod zp n M0 X))) (PreH3 : (rep_matrix l n (n + 1) M0)) (PreH4 : (mat_mod zp n (n + 1) M0)) (PreH5 : (rep_vector lx2 n X)) (PreH6 : (retval_3 ≠ (0 : Int))) (PreH7 : (rep_matrix l2 n (n + 1) M2)) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X)) (PreH10 : (gauss_success zp n M0 X)) (PreH11 : ((n * 1) > (0 : Int))) (PreH12 : (retval_2 ≠ (0 : Int))) (PreH13 : (((@Zlength Int) (entries)) = (n * 1))) (PreH14 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH15 : ((n * (n + 1)) > (0 : Int))) (PreH16 : (retval ≠ (0 : Int))) (PreH17 : (n ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : ((0 : Int) <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : ( AUXLib.Prime.prime  zp)) (PreH24 : ((0 : Int) <= (n * (n + 1)))) (PreH25 : ((n * (n + 1)) <= INT_MAX)) (PreH26 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1) M0)) (PreH29 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array retval (n * (n + 1)) l2)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((n * (n + 1)) > (0 : Int)) -> (retval ≠ (0 : Int))) ” &&
  “ (retval_4 = (0 : Int)) ” &&
  “ ¬((aug_solution_mod zp n M0 X)) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ” &&
  “ (rep_vector lx2 n X) ” &&
  “ (retval_3 ≠ (0 : Int)) ” &&
  “ (rep_matrix l2 n (n + 1) M2) ” &&
  “ (retval_3 = 1) ” &&
  “ (rep_vector lx2 n X) ” &&
  “ (gauss_success zp n M0 X) ” &&
  “ ((n * 1) > (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (n * 1)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (mpz_array retval (n * (n + 1)) l2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)

noncomputable def test_gauss_solution_mod_gmp_partial_solve_wit_14 : Prop :=
  forall (M0 : matrix) (l : (List Int)) (zp : Int) (n : Int) (p : Int) (aug : Int) (retval : Int) (retval_2 : Int) (entries : (List Int)) (retval_3 : Int) (M2 : matrix) (l2 : (List Int)) (X : vector) ,
forall (PreH1 : (retval_3 = (0 : Int))) (PreH2 : (rep_matrix l2 n (n + 1) M2)) (PreH3 : (retval_3 = (0 : Int))) (PreH4 : ((n * 1) > (0 : Int))) (PreH5 : (retval_2 ≠ (0 : Int))) (PreH6 : (((@Zlength Int) (entries)) = (n * 1))) (PreH7 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) (PreH8 : ((n * (n + 1)) > (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (n ≠ (0 : Int))) (PreH11 : (p ≠ (0 : Int))) (PreH12 : (aug ≠ (0 : Int))) (PreH13 : ((0 : Int) <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : ( AUXLib.Prime.prime  zp)) (PreH17 : ((0 : Int) <= (n * (n + 1)))) (PreH18 : ((n * (n + 1)) <= INT_MAX)) (PreH19 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1) M0)) (PreH22 : (mat_mod zp n (n + 1) M0)) ,
  (store_Z p zp)
  ** (mpz_array retval (n * (n + 1)) l2)
  ** (mpz_array aug (n * (n + 1)) l)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((n * (n + 1)) > (0 : Int)) -> (retval ≠ (0 : Int))) ” &&
  “ (retval_3 = (0 : Int)) ” &&
  “ (rep_matrix l2 n (n + 1) M2) ” &&
  “ (retval_3 = (0 : Int)) ” &&
  “ ((n * 1) > (0 : Int)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (n * 1)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (n * 1))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (mpz_array retval (n * (n + 1)) l2)
  ** (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)

noncomputable def test_gauss_solution_mod_gmp_which_implies_wit_1 : Prop :=
  (
forall (M0 : matrix) (entries : (List Int)) (n : Int) (x : Int) ,
  (mpz_array x (n * 1) entries)
|--
  EX entries_2 : (List Int),
  (mpz_array x n entries_2)
) ∨
(
forall (M0 : matrix) (entries : (List Int)) (n : Int) (x : Int) ,
  (mpz_array x (n * 1) entries)
|--
  EX entries_2 : (List Int),
  (mpz_array x n entries_2)
)

noncomputable def test_gauss_solution_mod_gmp_which_implies_wit_2 : Prop :=
  (
forall (M0 : matrix) (entries : (List Int)) (n : Int) (x : Int) ,
  (mpz_array x n entries)
|--
  EX entries_2 : (List Int),
  (mpz_array x (n * 1) entries_2)
) ∨
(
forall (M0 : matrix) (entries : (List Int)) (n : Int) (x : Int) ,
  (mpz_array x n entries)
|--
  EX entries_2 : (List Int),
  (mpz_array x (n * 1) entries_2)
)


structure VC_Correct : Type where
  proof_of_test_gauss_solution_mod_gmp_safety_wit_1 : test_gauss_solution_mod_gmp_safety_wit_1
  proof_of_test_gauss_solution_mod_gmp_safety_wit_2 : test_gauss_solution_mod_gmp_safety_wit_2
  proof_of_test_gauss_solution_mod_gmp_safety_wit_3 : test_gauss_solution_mod_gmp_safety_wit_3
  proof_of_test_gauss_solution_mod_gmp_safety_wit_4 : test_gauss_solution_mod_gmp_safety_wit_4
  proof_of_test_gauss_solution_mod_gmp_safety_wit_5 : test_gauss_solution_mod_gmp_safety_wit_5
  proof_of_test_gauss_solution_mod_gmp_safety_wit_6 : test_gauss_solution_mod_gmp_safety_wit_6
  proof_of_test_gauss_solution_mod_gmp_safety_wit_7 : test_gauss_solution_mod_gmp_safety_wit_7
  proof_of_test_gauss_solution_mod_gmp_safety_wit_8 : test_gauss_solution_mod_gmp_safety_wit_8
  proof_of_test_gauss_solution_mod_gmp_safety_wit_9 : test_gauss_solution_mod_gmp_safety_wit_9
  proof_of_test_gauss_solution_mod_gmp_safety_wit_10 : test_gauss_solution_mod_gmp_safety_wit_10
  proof_of_test_gauss_solution_mod_gmp_safety_wit_11 : test_gauss_solution_mod_gmp_safety_wit_11
  proof_of_test_gauss_solution_mod_gmp_safety_wit_12 : test_gauss_solution_mod_gmp_safety_wit_12
  proof_of_test_gauss_solution_mod_gmp_safety_wit_13 : test_gauss_solution_mod_gmp_safety_wit_13
  proof_of_test_gauss_solution_mod_gmp_safety_wit_14 : test_gauss_solution_mod_gmp_safety_wit_14
  proof_of_test_gauss_solution_mod_gmp_safety_wit_15 : test_gauss_solution_mod_gmp_safety_wit_15
  proof_of_test_gauss_solution_mod_gmp_safety_wit_16 : test_gauss_solution_mod_gmp_safety_wit_16
  proof_of_test_gauss_solution_mod_gmp_safety_wit_17 : test_gauss_solution_mod_gmp_safety_wit_17
  proof_of_test_gauss_solution_mod_gmp_safety_wit_18 : test_gauss_solution_mod_gmp_safety_wit_18
  proof_of_test_gauss_solution_mod_gmp_safety_wit_19 : test_gauss_solution_mod_gmp_safety_wit_19
  proof_of_test_gauss_solution_mod_gmp_safety_wit_20 : test_gauss_solution_mod_gmp_safety_wit_20
  proof_of_test_gauss_solution_mod_gmp_safety_wit_21 : test_gauss_solution_mod_gmp_safety_wit_21
  proof_of_test_gauss_solution_mod_gmp_return_wit_1 : test_gauss_solution_mod_gmp_return_wit_1
  proof_of_test_gauss_solution_mod_gmp_return_wit_2 : test_gauss_solution_mod_gmp_return_wit_2
  proof_of_test_gauss_solution_mod_gmp_return_wit_3 : test_gauss_solution_mod_gmp_return_wit_3
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_1 : test_gauss_solution_mod_gmp_partial_solve_wit_1
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_2 : test_gauss_solution_mod_gmp_partial_solve_wit_2
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_3 : test_gauss_solution_mod_gmp_partial_solve_wit_3
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_4 : test_gauss_solution_mod_gmp_partial_solve_wit_4
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_5 : test_gauss_solution_mod_gmp_partial_solve_wit_5
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_6 : test_gauss_solution_mod_gmp_partial_solve_wit_6
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_7 : test_gauss_solution_mod_gmp_partial_solve_wit_7
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_8 : test_gauss_solution_mod_gmp_partial_solve_wit_8
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_9 : test_gauss_solution_mod_gmp_partial_solve_wit_9
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_10 : test_gauss_solution_mod_gmp_partial_solve_wit_10
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_11 : test_gauss_solution_mod_gmp_partial_solve_wit_11
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_12 : test_gauss_solution_mod_gmp_partial_solve_wit_12
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_13 : test_gauss_solution_mod_gmp_partial_solve_wit_13
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_14 : test_gauss_solution_mod_gmp_partial_solve_wit_14
  proof_of_test_gauss_solution_mod_gmp_return_wit_4 : test_gauss_solution_mod_gmp_return_wit_4
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_2_pure : test_gauss_solution_mod_gmp_partial_solve_wit_2_pure
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_4_pure : test_gauss_solution_mod_gmp_partial_solve_wit_4_pure
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_9_pure : test_gauss_solution_mod_gmp_partial_solve_wit_9_pure
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_10_pure : test_gauss_solution_mod_gmp_partial_solve_wit_10_pure
  proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_11_pure : test_gauss_solution_mod_gmp_partial_solve_wit_11_pure
  proof_of_test_gauss_solution_mod_gmp_which_implies_wit_1 : test_gauss_solution_mod_gmp_which_implies_wit_1
  proof_of_test_gauss_solution_mod_gmp_which_implies_wit_2 : test_gauss_solution_mod_gmp_which_implies_wit_2

end SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_goal
