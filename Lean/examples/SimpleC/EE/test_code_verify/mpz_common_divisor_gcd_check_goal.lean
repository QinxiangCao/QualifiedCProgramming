import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.test_code_verify.gmp_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.mpz_common_divisor_gcd_check_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.gmp_model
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

noncomputable def mpz_common_divisor_gcd_check_safety_wit_1 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (ptr : Int) (size : Int) (cap : Int) ,
forall (PreH1 : (same_sign D size)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (Z.divide D A)) (PreH5 : (Z.divide D B)) ,
  ((&((d # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** (uintArray.undef_seg ptr (Zabs (size)) cap)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)))
  ** ((&((d # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&((d # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** (store_Z retval (Zgcd (A) (B)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "g" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mpz_common_divisor_gcd_check_safety_wit_2 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (limbs : Int) (capacity : Int) (g : Int) (g__mp_size : Int) ,
forall (PreH1 : (Z.divide D (Zgcd (A) (B)))) (PreH2 : ((0 : Int) <= capacity)) (PreH3 : (g__mp_size = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "g" ) )) # Ptr |-> (g))
  ** ((&((g # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (g__mp_size))
  ** ((&((g # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&((g # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (limbs))
  ** ((( &( "ok" ) )) # Int |->_)
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (mpd_store_Z_compact UINT_MOD limbs (0 : Int) (0 : Int))
  ** (uintArray.undef_seg limbs (0 : Int) capacity)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mpz_common_divisor_gcd_check_safety_wit_3 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (limbs : Int) (capacity : Int) (g : Int) (g__mp_size : Int) ,
forall (PreH1 : (g__mp_size ≠ (0 : Int))) (PreH2 : (Z.divide D (Zgcd (A) (B)))) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (g__mp_size = (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "g" ) )) # Ptr |-> (g))
  ** ((&((g # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (g__mp_size))
  ** ((&((g # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&((g # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (limbs))
  ** ((( &( "ok" ) )) # Int |->_)
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (mpd_store_Z_compact UINT_MOD limbs (0 : Int) (0 : Int))
  ** (uintArray.undef_seg limbs (0 : Int) capacity)
|--
  “ False ”

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_1 : Prop :=
  (
forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) ,
forall (PreH1 : (retval = retval)) (PreH2 : (D ≠ (0 : Int))) (PreH3 : ((Zgcd (A) (B)) = ((qv * D) + rv))) (PreH4 : ((Zabs (rv)) < (Zabs (D)))) (PreH5 : (rv = (0 : Int))) (PreH6 : (size ≠ (0 : Int))) (PreH7 : (same_sign D size)) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (Z.divide D A)) (PreH11 : (Z.divide D B)) ,
  (store_Z retval rv)
  ** (store_Z d D)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  EX limbs : Int, EX capacity : Int, EX g__mp_size : Int,
  “ (Z.divide D (Zgcd (A) (B))) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (g__mp_size = (0 : Int)) ”
  &&  ((&((retval # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (g__mp_size))
  ** ((&((retval # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&((retval # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (limbs))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (mpd_store_Z_compact UINT_MOD limbs (0 : Int) (0 : Int))
  ** (uintArray.undef_seg limbs (0 : Int) capacity)
) ∨
(
forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign rv size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D ≠ (0 : Int))) (PreH4 : ((Zgcd (A) (B)) = ((qv * D) + rv))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (rv = (0 : Int))) (PreH7 : (size ≠ (0 : Int))) (PreH8 : (same_sign D size)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (Z.divide D A)) (PreH12 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)))
  ** (store_Z d D)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ ((0 : Int) <= cap_2) ” &&
  “ (Z.divide D ((qv * D) + (0 : Int))) ” &&
  “ (size_2 = (0 : Int)) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (mpd_store_Z_compact UINT_MOD ptr (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr (0 : Int) cap_2)
)

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_1 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign rv size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D ≠ (0 : Int))) (PreH4 : ((Zgcd (A) (B)) = ((qv * D) + rv))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (rv = (0 : Int))) (PreH7 : (size ≠ (0 : Int))) (PreH8 : (same_sign D size)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (Z.divide D A)) (PreH12 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)))
  ** (store_Z d D)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ ((0 : Int) <= cap_2) ”

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_2 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign rv size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D ≠ (0 : Int))) (PreH4 : ((Zgcd (A) (B)) = ((qv * D) + rv))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (rv = (0 : Int))) (PreH7 : (size ≠ (0 : Int))) (PreH8 : (same_sign D size)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (Z.divide D A)) (PreH12 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)))
  ** (store_Z d D)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (Z.divide D ((qv * D) + (0 : Int))) ”

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_3 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign rv size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D ≠ (0 : Int))) (PreH4 : ((Zgcd (A) (B)) = ((qv * D) + rv))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (rv = (0 : Int))) (PreH7 : (size ≠ (0 : Int))) (PreH8 : (same_sign D size)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (Z.divide D A)) (PreH12 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)))
  ** (store_Z d D)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (size_2 = (0 : Int)) ”

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_spatial : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign rv size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D ≠ (0 : Int))) (PreH4 : ((Zgcd (A) (B)) = ((qv * D) + rv))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (rv = (0 : Int))) (PreH7 : (size ≠ (0 : Int))) (PreH8 : (same_sign D size)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (Z.divide D A)) (PreH12 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)))
  ** (store_Z d D)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (mpd_store_Z_compact UINT_MOD ptr (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr (0 : Int) cap_2)

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_2 : Prop :=
  (
forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) ,
forall (PreH1 : (retval = retval)) (PreH2 : (D ≠ (0 : Int))) (PreH3 : ((Zgcd (A) (B)) = ((qv * D) + rv))) (PreH4 : ((Zabs (rv)) < (Zabs (D)))) (PreH5 : (same_sign rv (Zgcd (A) (B)))) (PreH6 : (size ≠ (0 : Int))) (PreH7 : (same_sign D size)) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (Z.divide D A)) (PreH11 : (Z.divide D B)) ,
  (store_Z retval rv)
  ** (store_Z d D)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  EX limbs : Int, EX capacity : Int, EX g__mp_size : Int,
  “ (Z.divide D (Zgcd (A) (B))) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (g__mp_size = (0 : Int)) ”
  &&  ((&((retval # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (g__mp_size))
  ** ((&((retval # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&((retval # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (limbs))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (mpd_store_Z_compact UINT_MOD limbs (0 : Int) (0 : Int))
  ** (uintArray.undef_seg limbs (0 : Int) capacity)
) ∨
(
forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign rv size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D ≠ (0 : Int))) (PreH4 : ((Zgcd (A) (B)) = ((qv * D) + rv))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (same_sign rv (Zgcd (A) (B)))) (PreH7 : (size ≠ (0 : Int))) (PreH8 : (same_sign D size)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (Z.divide D A)) (PreH12 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)))
  ** (store_Z d D)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ ((0 : Int) <= cap_2) ” &&
  “ (Z.divide D ((qv * D) + rv)) ” &&
  “ (size_2 = (0 : Int)) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (mpd_store_Z_compact UINT_MOD ptr (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr (0 : Int) cap_2)
)

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_1 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign rv size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D ≠ (0 : Int))) (PreH4 : ((Zgcd (A) (B)) = ((qv * D) + rv))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (same_sign rv (Zgcd (A) (B)))) (PreH7 : (size ≠ (0 : Int))) (PreH8 : (same_sign D size)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (Z.divide D A)) (PreH12 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)))
  ** (store_Z d D)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ ((0 : Int) <= cap_2) ”

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_2 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign rv size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D ≠ (0 : Int))) (PreH4 : ((Zgcd (A) (B)) = ((qv * D) + rv))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (same_sign rv (Zgcd (A) (B)))) (PreH7 : (size ≠ (0 : Int))) (PreH8 : (same_sign D size)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (Z.divide D A)) (PreH12 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)))
  ** (store_Z d D)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (Z.divide D ((qv * D) + rv)) ”

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_3 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign rv size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D ≠ (0 : Int))) (PreH4 : ((Zgcd (A) (B)) = ((qv * D) + rv))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (same_sign rv (Zgcd (A) (B)))) (PreH7 : (size ≠ (0 : Int))) (PreH8 : (same_sign D size)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (Z.divide D A)) (PreH12 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)))
  ** (store_Z d D)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (size_2 = (0 : Int)) ”

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_spatial : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (size : Int) (cap : Int) (qv : Int) (rv : Int) (ptr : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign rv size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D ≠ (0 : Int))) (PreH4 : ((Zgcd (A) (B)) = ((qv * D) + rv))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (same_sign rv (Zgcd (A) (B)))) (PreH7 : (size ≠ (0 : Int))) (PreH8 : (same_sign D size)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval ≠ (0 : Int))) (PreH11 : (Z.divide D A)) (PreH12 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)))
  ** (store_Z d D)
  ** (store_Z a A)
  ** (store_Z b B)
|--
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (mpd_store_Z_compact UINT_MOD ptr (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr (0 : Int) cap_2)

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_3 : Prop :=
  (
forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (ptr : Int) (size : Int) (cap : Int) ,
forall (PreH1 : (size = (0 : Int))) (PreH2 : (same_sign D size)) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (Z.divide D A)) (PreH6 : (Z.divide D B)) ,
  ((&((d # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** (uintArray.undef_seg ptr (Zabs (size)) cap)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)))
  ** ((&((d # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&((d # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** (store_Z retval (Zgcd (A) (B)))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  EX limbs : Int, EX capacity : Int, EX g__mp_size : Int,
  “ (Z.divide D (Zgcd (A) (B))) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (g__mp_size = (0 : Int)) ”
  &&  ((&((retval # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (g__mp_size))
  ** ((&((retval # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&((retval # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (limbs))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (mpd_store_Z_compact UINT_MOD limbs (0 : Int) (0 : Int))
  ** (uintArray.undef_seg limbs (0 : Int) capacity)
) ∨
(
forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (retval : Int) (ptr : Int) (size : Int) (cap : Int) (ptr_2 : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign (Zgcd (A) (B)) size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (size = (0 : Int))) (PreH4 : (same_sign D size)) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (Z.divide D A)) (PreH8 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((Zgcd (A) (B)))) (Zabs (size_2)))
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ ((0 : Int) <= cap_2) ” &&
  “ (Z.divide D (Zgcd (A) (B))) ” &&
  “ (size_2 = (0 : Int)) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr_2 (0 : Int) cap_2)
)

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_1 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (retval : Int) (ptr : Int) (size : Int) (cap : Int) (ptr_2 : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign (Zgcd (A) (B)) size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (size = (0 : Int))) (PreH4 : (same_sign D size)) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (Z.divide D A)) (PreH8 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((Zgcd (A) (B)))) (Zabs (size_2)))
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ ((0 : Int) <= cap_2) ”

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_2 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (retval : Int) (ptr : Int) (size : Int) (cap : Int) (ptr_2 : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign (Zgcd (A) (B)) size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (size = (0 : Int))) (PreH4 : (same_sign D size)) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (Z.divide D A)) (PreH8 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((Zgcd (A) (B)))) (Zabs (size_2)))
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (Z.divide D (Zgcd (A) (B))) ”

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_3 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (retval : Int) (ptr : Int) (size : Int) (cap : Int) (ptr_2 : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign (Zgcd (A) (B)) size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (size = (0 : Int))) (PreH4 : (same_sign D size)) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (Z.divide D A)) (PreH8 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((Zgcd (A) (B)))) (Zabs (size_2)))
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (size_2 = (0 : Int)) ”

noncomputable def mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_spatial : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (retval : Int) (ptr : Int) (size : Int) (cap : Int) (ptr_2 : Int) (size_2 : Int) (cap_2 : Int) ,
forall (PreH1 : (same_sign (Zgcd (A) (B)) size_2)) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (size = (0 : Int))) (PreH4 : (same_sign D size)) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (Z.divide D A)) (PreH8 : (Z.divide D B)) ,
  (uintArray.undef_seg ptr_2 (Zabs (size_2)) cap_2)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((Zgcd (A) (B)))) (Zabs (size_2)))
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (mpd_store_Z_compact UINT_MOD ptr_2 (0 : Int) (0 : Int))
  ** (uintArray.undef_seg ptr_2 (0 : Int) cap_2)

noncomputable def mpz_common_divisor_gcd_check_entail_wit_2 : Prop :=
  (
forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (limbs : Int) (capacity : Int) (g : Int) (g__mp_size : Int) ,
forall (PreH1 : (g__mp_size = (0 : Int))) (PreH2 : (Z.divide D (Zgcd (A) (B)))) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (g__mp_size = (0 : Int))) ,
  ((&((g # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (g__mp_size))
  ** ((&((g # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&((g # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (limbs))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (mpd_store_Z_compact UINT_MOD limbs (0 : Int) (0 : Int))
  ** (uintArray.undef_seg limbs (0 : Int) capacity)
|--
  “ (1 = 1) ” &&
  “ (Z.divide D (Zgcd (A) (B))) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (store_Z g (0 : Int))
) ∨
(
forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (limbs : Int) (capacity : Int) (g__mp_size : Int) ,
forall (PreH1 : (g__mp_size = (0 : Int))) (PreH2 : (Z.divide D (Zgcd (A) (B)))) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (g__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (mpd_store_Z_compact UINT_MOD limbs (0 : Int) (0 : Int))
  ** (uintArray.undef_seg limbs (0 : Int) capacity)
|--
  “ ((Zabs ((0 : Int))) <= capacity) ” &&
  “ (same_sign (0 : Int) (0 : Int)) ”
  &&  (uintArray.undef_seg limbs (Zabs (g__mp_size)) capacity)
  ** (mpd_store_Z_compact UINT_MOD limbs (Zabs ((0 : Int))) (Zabs (g__mp_size)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
)

noncomputable def mpz_common_divisor_gcd_check_entail_wit_2_split_goal_1 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (limbs : Int) (capacity : Int) (g__mp_size : Int) ,
forall (PreH1 : (g__mp_size = (0 : Int))) (PreH2 : (Z.divide D (Zgcd (A) (B)))) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (g__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (mpd_store_Z_compact UINT_MOD limbs (0 : Int) (0 : Int))
  ** (uintArray.undef_seg limbs (0 : Int) capacity)
|--
  “ ((Zabs ((0 : Int))) <= capacity) ”

noncomputable def mpz_common_divisor_gcd_check_entail_wit_2_split_goal_2 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (limbs : Int) (capacity : Int) (g__mp_size : Int) ,
forall (PreH1 : (g__mp_size = (0 : Int))) (PreH2 : (Z.divide D (Zgcd (A) (B)))) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (g__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (mpd_store_Z_compact UINT_MOD limbs (0 : Int) (0 : Int))
  ** (uintArray.undef_seg limbs (0 : Int) capacity)
|--
  “ (same_sign (0 : Int) (0 : Int)) ”

noncomputable def mpz_common_divisor_gcd_check_entail_wit_2_split_goal_spatial : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (limbs : Int) (capacity : Int) (g__mp_size : Int) ,
forall (PreH1 : (g__mp_size = (0 : Int))) (PreH2 : (Z.divide D (Zgcd (A) (B)))) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (g__mp_size = (0 : Int))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (mpd_store_Z_compact UINT_MOD limbs (0 : Int) (0 : Int))
  ** (uintArray.undef_seg limbs (0 : Int) capacity)
|--
  (uintArray.undef_seg limbs (Zabs (g__mp_size)) capacity)
  ** (mpd_store_Z_compact UINT_MOD limbs (Zabs ((0 : Int))) (Zabs (g__mp_size)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)

noncomputable def mpz_common_divisor_gcd_check_return_wit_1 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (ok : Int) ,
forall (PreH1 : (ok = 1)) (PreH2 : (Z.divide D (Zgcd (A) (B)))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
|--
  “ (ok = 1) ” &&
  “ (Z.divide D (Zgcd (A) (B))) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)

noncomputable def mpz_common_divisor_gcd_check_partial_solve_wit_1 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) ,
forall (PreH1 : (Z.divide D A)) (PreH2 : (Z.divide D B)) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
|--
  “ (Z.divide D A) ” &&
  “ (Z.divide D B) ”
  &&  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)

noncomputable def mpz_common_divisor_gcd_check_partial_solve_wit_2 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (Z.divide D A)) (PreH3 : (Z.divide D B)) ,
  ((&((retval # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&((retval # "__mpz_struct")  ->ₛ "_mp_size")) # Int |->_)
  ** ((&((retval # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (Z.divide D A) ” &&
  “ (Z.divide D B) ”
  &&  ((&((retval # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&((retval # "__mpz_struct")  ->ₛ "_mp_size")) # Int |->_)
  ** ((&((retval # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)

noncomputable def mpz_common_divisor_gcd_check_partial_solve_wit_3 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (Z.divide D A)) (PreH3 : (Z.divide D B)) ,
  (store_Z retval (0 : Int))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (Z.divide D A) ” &&
  “ (Z.divide D B) ”
  &&  (store_Z retval (0 : Int))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)

noncomputable def mpz_common_divisor_gcd_check_partial_solve_wit_4 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (Z.divide D A)) (PreH3 : (Z.divide D B)) ,
  (store_Z retval (Zgcd (A) (B)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
|--
  EX ptr : Int, EX size : Int, EX cap : Int,
  “ (same_sign D size) ” &&
  “ ((Zabs (size)) <= cap) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (Z.divide D A) ” &&
  “ (Z.divide D B) ”
  &&  ((&((d # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** (uintArray.undef_seg ptr (Zabs (size)) cap)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)))
  ** ((&((d # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&((d # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** (store_Z retval (Zgcd (A) (B)))
  ** (store_Z a A)
  ** (store_Z b B)

noncomputable def mpz_common_divisor_gcd_check_partial_solve_wit_5_pure : Prop :=
  (
forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (ptr : Int) (size : Int) (cap : Int) ,
forall (PreH1 : (size ≠ (0 : Int))) (PreH2 : (same_sign D size)) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (Z.divide D A)) (PreH6 : (Z.divide D B)) ,
  ((&((d # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** (uintArray.undef_seg ptr (Zabs (size)) cap)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)))
  ** ((&((d # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&((d # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** (store_Z retval (Zgcd (A) (B)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "g" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ (D ≠ (0 : Int)) ”
) ∨
(
forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (ptr : Int) (size : Int) (cap : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (size ≠ (0 : Int))) (PreH6 : (same_sign D size)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : (Z.divide D A)) (PreH10 : (Z.divide D B)) ,
  ((&((d # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** (uintArray.undef_seg ptr (Zabs (size)) cap)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)))
  ** ((&((d # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&((d # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** (store_Z retval (Zgcd (A) (B)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "g" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ (D ≠ (0 : Int)) ”
)

noncomputable def mpz_common_divisor_gcd_check_partial_solve_wit_5_pure_split_goal_1 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (ptr : Int) (size : Int) (cap : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (size ≠ (0 : Int))) (PreH6 : (same_sign D size)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : (Z.divide D A)) (PreH10 : (Z.divide D B)) ,
  ((&((d # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** (uintArray.undef_seg ptr (Zabs (size)) cap)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)))
  ** ((&((d # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&((d # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** (store_Z retval (Zgcd (A) (B)))
  ** (store_Z a A)
  ** (store_Z b B)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "g" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "d" ) )) # Ptr |-> (d))
|--
  “ (D ≠ (0 : Int)) ”

noncomputable def mpz_common_divisor_gcd_check_partial_solve_wit_5_aux : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (retval : Int) (ptr : Int) (size : Int) (cap : Int) ,
forall (PreH1 : (size ≠ (0 : Int))) (PreH2 : (same_sign D size)) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (Z.divide D A)) (PreH6 : (Z.divide D B)) ,
  ((&((d # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** (uintArray.undef_seg ptr (Zabs (size)) cap)
  ** (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)))
  ** ((&((d # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((&((d # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** (store_Z retval (Zgcd (A) (B)))
  ** (store_Z a A)
  ** (store_Z b B)
|--
  “ (retval = retval) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (D ≠ (0 : Int)) ” &&
  “ (size ≠ (0 : Int)) ” &&
  “ (same_sign D size) ” &&
  “ ((Zabs (size)) <= cap) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (Z.divide D A) ” &&
  “ (Z.divide D B) ”
  &&  (store_Z retval (Zgcd (A) (B)))
  ** (store_Z d D)
  ** (store_Z a A)
  ** (store_Z b B)

noncomputable def mpz_common_divisor_gcd_check_partial_solve_wit_5 : Prop := mpz_common_divisor_gcd_check_partial_solve_wit_5_pure -> mpz_common_divisor_gcd_check_partial_solve_wit_5_aux

noncomputable def mpz_common_divisor_gcd_check_partial_solve_wit_6 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (ok : Int) (g : Int) ,
forall (PreH1 : (ok = 1)) (PreH2 : (Z.divide D (Zgcd (A) (B)))) ,
  (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
  ** (store_Z g (0 : Int))
|--
  “ (ok = 1) ” &&
  “ (Z.divide D (Zgcd (A) (B))) ”
  &&  (store_Z g (0 : Int))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)

noncomputable def mpz_common_divisor_gcd_check_partial_solve_wit_7 : Prop :=
  forall (A : Int) (B : Int) (D : Int) (a : Int) (b : Int) (d : Int) (ok : Int) (g : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (ok = 1)) (PreH2 : (Z.divide D (Zgcd (A) (B)))) ,
  ((&((g # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&((g # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&((g # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)
|--
  “ (ok = 1) ” &&
  “ (Z.divide D (Zgcd (A) (B))) ”
  &&  ((&((g # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&((g # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&((g # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_Z a A)
  ** (store_Z b B)
  ** (store_Z d D)


structure VC_Correct : Type where
  proof_of_mpz_common_divisor_gcd_check_safety_wit_1 : mpz_common_divisor_gcd_check_safety_wit_1
  proof_of_mpz_common_divisor_gcd_check_safety_wit_2 : mpz_common_divisor_gcd_check_safety_wit_2
  proof_of_mpz_common_divisor_gcd_check_safety_wit_3 : mpz_common_divisor_gcd_check_safety_wit_3
  proof_of_mpz_common_divisor_gcd_check_return_wit_1 : mpz_common_divisor_gcd_check_return_wit_1
  proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_1 : mpz_common_divisor_gcd_check_partial_solve_wit_1
  proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_2 : mpz_common_divisor_gcd_check_partial_solve_wit_2
  proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_3 : mpz_common_divisor_gcd_check_partial_solve_wit_3
  proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_4 : mpz_common_divisor_gcd_check_partial_solve_wit_4
  proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_5 : mpz_common_divisor_gcd_check_partial_solve_wit_5
  proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_6 : mpz_common_divisor_gcd_check_partial_solve_wit_6
  proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_7 : mpz_common_divisor_gcd_check_partial_solve_wit_7
  proof_of_mpz_common_divisor_gcd_check_entail_wit_1_1 : mpz_common_divisor_gcd_check_entail_wit_1_1
  proof_of_mpz_common_divisor_gcd_check_entail_wit_1_2 : mpz_common_divisor_gcd_check_entail_wit_1_2
  proof_of_mpz_common_divisor_gcd_check_entail_wit_1_3 : mpz_common_divisor_gcd_check_entail_wit_1_3
  proof_of_mpz_common_divisor_gcd_check_entail_wit_2 : mpz_common_divisor_gcd_check_entail_wit_2
  proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_5_pure : mpz_common_divisor_gcd_check_partial_solve_wit_5_pure

end SimpleC.EE.test_code_verify.mpz_common_divisor_gcd_check_goal
