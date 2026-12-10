import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.test_code_verify.gmp_header_model
import SimpleC.EE.test_code_verify.gmp_array_model
import SimpleC.EE.test_code_verify.gmp_matrix_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.check_solution_mod_gmp_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.gmp_header_model
open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model SimpleC.EE.test_code_verify.gmp_matrix_model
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

structure Record__mpz_struct where
  make_record___mpz_struct ::
  __mpz_struct__mp_alloc : Int
  __mpz_struct__mp_size : Int
  __mpz_struct__mp_d : Int
export Record__mpz_struct (make_record___mpz_struct __mpz_struct__mp_alloc __mpz_struct__mp_size __mpz_struct__mp_d)

noncomputable def zero_record___mpz_struct : Record__mpz_struct :=
  make_record___mpz_struct (0 : Int) (0 : Int) (0 : Int)

noncomputable def StructPred__mpz_struct (x : Int) (v : Record__mpz_struct) : SacContext.rules.expr :=
  ((&(x # "__mpz_struct" ->ₛ "_mp_alloc")) # Int |-> (v.__mpz_struct__mp_alloc)) **
  ((&(x # "__mpz_struct" ->ₛ "_mp_size")) # Int |-> (v.__mpz_struct__mp_size)) **
  ((&(x # "__mpz_struct" ->ₛ "_mp_d")) # Ptr |-> (v.__mpz_struct__mp_d))

noncomputable def UndefStructPred__mpz_struct (x : Int) : SacContext.rules.expr :=
  ((&(x # "__mpz_struct" ->ₛ "_mp_alloc")) # Int |->_) **
  ((&(x # "__mpz_struct" ->ₛ "_mp_size")) # Int |->_) **
  ((&(x # "__mpz_struct" ->ₛ "_mp_d")) # Ptr |->_)

noncomputable def check_solution_mod_gmp_safety_wit_1 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH6 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH7 : ((n * (n + 1)) <= INT_MAX)) (PreH8 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH11 : (mat_mod modulus n (n + 1) original_matrix)) (PreH12 : (rep_vector solution_entries n solution)) ,
  ((( &( "cols" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def check_solution_mod_gmp_safety_wit_2 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH6 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH7 : ((n * (n + 1)) <= INT_MAX)) (PreH8 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH11 : (mat_mod modulus n (n + 1) original_matrix)) (PreH12 : (rep_vector solution_entries n solution)) ,
  ((( &( "cols" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_solution_mod_gmp_safety_wit_3 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH6 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH7 : ((n * (n + 1)) <= INT_MAX)) (PreH8 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH11 : (mat_mod modulus n (n + 1) original_matrix)) (PreH12 : (rep_vector solution_entries n solution)) ,
  ((( &( "result" ) )) # Bool |->_)
  ** (store_Z ( &( "residue" ) ) (0 : Int))
  ** (store_Z ( &( "product" ) ) (0 : Int))
  ** (store_Z ( &( "sum" ) ) (0 : Int))
  ** ((( &( "cols" ) )) # Int |-> ((n + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_solution_mod_gmp_safety_wit_4 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH6 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH7 : ((n * (n + 1)) <= INT_MAX)) (PreH8 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH11 : (mat_mod modulus n (n + 1) original_matrix)) (PreH12 : (rep_vector solution_entries n solution)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "result" ) )) # Bool |-> (1))
  ** (store_Z ( &( "residue" ) ) (0 : Int))
  ** (store_Z ( &( "product" ) ) (0 : Int))
  ** (store_Z ( &( "sum" ) ) (0 : Int))
  ** ((( &( "cols" ) )) # Int |-> ((n + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_solution_mod_gmp_safety_wit_5 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = 1)) (PreH19 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ False ”

noncomputable def check_solution_mod_gmp_safety_wit_6 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (result ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = (0 : Int))) (PreH19 : ((0 : Int) <= row)) (PreH20 : (row < i)) (PreH21 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ False ”

noncomputable def check_solution_mod_gmp_safety_wit_7 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = 1)) (PreH19 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_solution_mod_gmp_safety_wit_8 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = 1)) (PreH19 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((( &( "j" ) )) # Int |->_)
  ** (store_Z ( &( "sum" ) ) (0 : Int))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_solution_mod_gmp_safety_wit_9 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (aug ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n * cols) <= INT_MAX)) (PreH10 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= n)) (PreH16 : ((0 : Int) <= ((i * cols) + j))) (PreH17 : (((i * cols) + j) < (n * cols))) (PreH18 : ((0 : Int) <= ((i * cols) + n))) (PreH19 : (((i * cols) + n) < (n * cols))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix)) (PreH22 : (mat_mod modulus n cols original_matrix)) (PreH23 : (rep_vector solution_entries n solution)) (PreH24 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ ((i * cols) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * cols)) ”

noncomputable def check_solution_mod_gmp_safety_wit_10 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (aug ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n * cols) <= INT_MAX)) (PreH10 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= n)) (PreH16 : ((0 : Int) <= ((i * cols) + j))) (PreH17 : (((i * cols) + j) < (n * cols))) (PreH18 : ((0 : Int) <= ((i * cols) + n))) (PreH19 : (((i * cols) + n) < (n * cols))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix)) (PreH22 : (mat_mod modulus n cols original_matrix)) (PreH23 : (rep_vector solution_entries n solution)) (PreH24 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z ( &( "sum" ) ) ((dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) + (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int))))))
  ** (store_Z ( &( "product" ) ) (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int)))))
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (store_Z p modulus)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def check_solution_mod_gmp_safety_wit_11 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (aug ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n * cols) <= INT_MAX)) (PreH10 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= n)) (PreH16 : ((0 : Int) <= ((i * cols) + j))) (PreH17 : (((i * cols) + j) < (n * cols))) (PreH18 : ((0 : Int) <= ((i * cols) + n))) (PreH19 : (((i * cols) + n) < (n * cols))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix)) (PreH22 : (mat_mod modulus n cols original_matrix)) (PreH23 : (rep_vector solution_entries n solution)) (PreH24 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z ( &( "sum" ) ) ((dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) + (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int))))))
  ** (store_Z ( &( "product" ) ) (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int)))))
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (store_Z p modulus)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_solution_mod_gmp_safety_wit_12 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) ,
forall (PreH1 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : (p ≠ (0 : Int))) (PreH7 : (aug ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n * cols) <= INT_MAX)) (PreH11 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH12 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= n)) (PreH17 : ((0 : Int) <= ((i * cols) + j))) (PreH18 : (((i * cols) + j) < (n * cols))) (PreH19 : ((0 : Int) <= ((i * cols) + n))) (PreH20 : (((i * cols) + n) < (n * cols))) (PreH21 : (result = 1)) (PreH22 : (rep_matrix original_entries n cols original_matrix)) (PreH23 : (mat_mod modulus n cols original_matrix)) (PreH24 : (rep_vector solution_entries n solution)) (PreH25 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ ((i * cols) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * cols)) ”

noncomputable def check_solution_mod_gmp_safety_wit_13 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (normalized_value < ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH2 : (retval = (-1))) (PreH3 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH4 : (j >= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 256)) (PreH7 : (cols = (n + 1))) (PreH8 : (p ≠ (0 : Int))) (PreH9 : (aug ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : ((0 : Int) < modulus)) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= n)) (PreH19 : ((0 : Int) <= ((i * cols) + j))) (PreH20 : (((i * cols) + j) < (n * cols))) (PreH21 : ((0 : Int) <= ((i * cols) + n))) (PreH22 : (((i * cols) + n) < (n * cols))) (PreH23 : (result = 1)) (PreH24 : (rep_matrix original_entries n cols original_matrix)) (PreH25 : (mat_mod modulus n cols original_matrix)) (PreH26 : (rep_vector solution_entries n solution)) (PreH27 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_solution_mod_gmp_safety_wit_14 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (normalized_value = ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH2 : (retval = (0 : Int))) (PreH3 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH4 : (j >= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 256)) (PreH7 : (cols = (n + 1))) (PreH8 : (p ≠ (0 : Int))) (PreH9 : (aug ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : ((0 : Int) < modulus)) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= n)) (PreH19 : ((0 : Int) <= ((i * cols) + j))) (PreH20 : (((i * cols) + j) < (n * cols))) (PreH21 : ((0 : Int) <= ((i * cols) + n))) (PreH22 : (((i * cols) + n) < (n * cols))) (PreH23 : (result = 1)) (PreH24 : (rep_matrix original_entries n cols original_matrix)) (PreH25 : (mat_mod modulus n cols original_matrix)) (PreH26 : (rep_vector solution_entries n solution)) (PreH27 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_solution_mod_gmp_safety_wit_15 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (normalized_value > ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH2 : (retval = 1)) (PreH3 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH4 : (j >= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 256)) (PreH7 : (cols = (n + 1))) (PreH8 : (p ≠ (0 : Int))) (PreH9 : (aug ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : ((0 : Int) < modulus)) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= n)) (PreH19 : ((0 : Int) <= ((i * cols) + j))) (PreH20 : (((i * cols) + j) < (n * cols))) (PreH21 : ((0 : Int) <= ((i * cols) + n))) (PreH22 : (((i * cols) + n) < (n * cols))) (PreH23 : (result = 1)) (PreH24 : (rep_matrix original_entries n cols original_matrix)) (PreH25 : (mat_mod modulus n cols original_matrix)) (PreH26 : (rep_vector solution_entries n solution)) (PreH27 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_solution_mod_gmp_safety_wit_16 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (normalized_value < ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (-1))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ False ”

noncomputable def check_solution_mod_gmp_safety_wit_17 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value = ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ False ”

noncomputable def check_solution_mod_gmp_safety_wit_18 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (normalized_value > ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = 1)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ False ”

noncomputable def check_solution_mod_gmp_safety_wit_19 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value < ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (-1))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_solution_mod_gmp_safety_wit_20 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value > ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = 1)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_solution_mod_gmp_safety_wit_21 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value < ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (-1))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def check_solution_mod_gmp_safety_wit_22 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value < ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (-1))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_solution_mod_gmp_safety_wit_23 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value > ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = 1)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def check_solution_mod_gmp_safety_wit_24 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value > ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = 1)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> ((0 : Int)))
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_solution_mod_gmp_safety_wit_25 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (normalized_value = ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def check_solution_mod_gmp_safety_wit_26 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (normalized_value = ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_solution_mod_gmp_entail_wit_1 : Prop :=
  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH6 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH7 : ((n * (n + 1)) <= INT_MAX)) (PreH8 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH11 : (mat_mod modulus n (n + 1) original_matrix)) (PreH12 : (rep_vector solution_entries n solution)) ,
  (store_Z ( &( "residue" ) ) (0 : Int))
  ** (store_Z ( &( "product" ) ) (0 : Int))
  ** (store_Z ( &( "sum" ) ) (0 : Int))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
|--
  EX sum_value : Int, EX product_value : Int, EX residue_value : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ ((n + 1) = (n + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (1 = 1) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < (0 : Int))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * (n + 1)) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH6 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH7 : ((n * (n + 1)) <= INT_MAX)) (PreH8 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH11 : (mat_mod modulus n (n + 1) original_matrix)) (PreH12 : (rep_vector solution_entries n solution)) ,
  TT && emp 
|--
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < (0 : Int))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * (n + 1)) + n)) (original_entries) ((0 : Int))))) ”
  &&  emp
)

noncomputable def check_solution_mod_gmp_entail_wit_1_split_goal_1 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH6 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH7 : ((n * (n + 1)) <= INT_MAX)) (PreH8 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH11 : (mat_mod modulus n (n + 1) original_matrix)) (PreH12 : (rep_vector solution_entries n solution)) ,
  forall (row : Int), ((((0 : Int) <= row) ∧ (row < (0 : Int))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * (n + 1)) + n)) (original_entries) ((0 : Int)))))

noncomputable def check_solution_mod_gmp_entail_wit_2_1 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = (0 : Int))) (PreH18 : ((0 : Int) <= row)) (PreH19 : (row < i)) (PreH20 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (i >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = (0 : Int)) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < i) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)

noncomputable def check_solution_mod_gmp_entail_wit_2_2 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = 1)) (PreH18 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (i >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = 1) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)

noncomputable def check_solution_mod_gmp_entail_wit_2_3 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = 1)) (PreH19 : forall (row_2 : Int), ((((0 : Int) <= row_2) ∧ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Int) (((row_2 * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  (EX sum_value_2 : Int, EX product_value_2 : Int, EX residue_value_2 : Int, EX row : Int,
  “ (i >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = (0 : Int)) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < i) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value_2)
  ** (store_Z ( &( "product" ) ) product_value_2)
  ** (store_Z ( &( "residue" ) ) residue_value_2))
  ||
  (“ (i >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = 1) ” &&
  “ forall (row_2 : Int), ((((0 : Int) <= row_2) ∧ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Int) (((row_2 * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value))
  ||
  (EX sum_value_2 : Int, EX product_value_2 : Int, EX residue_value_2 : Int, EX row : Int,
  “ (result = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = (0 : Int)) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < i) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value_2)
  ** (store_Z ( &( "product" ) ) product_value_2)
  ** (store_Z ( &( "residue" ) ) residue_value_2))

noncomputable def check_solution_mod_gmp_entail_wit_2_4 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (result = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = (0 : Int))) (PreH19 : ((0 : Int) <= row)) (PreH20 : (row < i)) (PreH21 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (result = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = (0 : Int)) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < i) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)

noncomputable def check_solution_mod_gmp_entail_wit_3_1 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = 1)) (PreH19 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (result ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = 1) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)

noncomputable def check_solution_mod_gmp_entail_wit_3_2 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (result ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = (0 : Int))) (PreH19 : ((0 : Int) <= row)) (PreH20 : (row < i)) (PreH21 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  EX sum_value_2 : Int, EX product_value_2 : Int, EX residue_value_2 : Int,
  “ (result ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = 1) ” &&
  “ forall (row_2 : Int), ((((0 : Int) <= row_2) ∧ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Int) (((row_2 * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value_2)
  ** (store_Z ( &( "product" ) ) product_value_2)
  ** (store_Z ( &( "residue" ) ) residue_value_2)

noncomputable def check_solution_mod_gmp_entail_wit_4 : Prop :=
  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = 1)) (PreH19 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z ( &( "sum" ) ) (0 : Int))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  EX product_value_2 : Int, EX residue_value_2 : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= ((i * cols) + (0 : Int))) ” &&
  “ (((i * cols) + (0 : Int)) < (n * cols)) ” &&
  “ ((0 : Int) <= ((i * cols) + n)) ” &&
  “ (((i * cols) + n) < (n * cols)) ” &&
  “ (result = 1) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) ((0 : Int))))
  ** (store_Z ( &( "product" ) ) product_value_2)
  ** (store_Z ( &( "residue" ) ) residue_value_2)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = 1)) (PreH19 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z ( &( "sum" ) ) (0 : Int))
  ** (store_Z p modulus)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  EX product_value_2 : Int, EX residue_value_2 : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= ((i * cols) + (0 : Int))) ” &&
  “ (((i * cols) + (0 : Int)) < (n * cols)) ” &&
  “ ((0 : Int) <= ((i * cols) + n)) ” &&
  “ (((i * cols) + n) < (n * cols)) ” &&
  “ (result = 1) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) ((0 : Int))))
  ** (store_Z ( &( "product" ) ) product_value_2)
  ** (store_Z ( &( "residue" ) ) residue_value_2)
)

noncomputable def check_solution_mod_gmp_entail_wit_5 : Prop :=
  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (aug ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n * cols) <= INT_MAX)) (PreH10 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= n)) (PreH16 : ((0 : Int) <= ((i * cols) + j))) (PreH17 : (((i * cols) + j) < (n * cols))) (PreH18 : ((0 : Int) <= ((i * cols) + n))) (PreH19 : (((i * cols) + n) < (n * cols))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix)) (PreH22 : (mat_mod modulus n cols original_matrix)) (PreH23 : (rep_vector solution_entries n solution)) (PreH24 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z ( &( "sum" ) ) ((dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) + (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int))))))
  ** (store_Z ( &( "product" ) ) (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int)))))
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z p modulus)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  EX product_value : Int, EX residue_value_2 : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= ((i * cols) + (j + 1))) ” &&
  “ (((i * cols) + (j + 1)) < (n * cols)) ” &&
  “ ((0 : Int) <= ((i * cols) + n)) ” &&
  “ (((i * cols) + n) < (n * cols)) ” &&
  “ (result = 1) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) ((j + 1))))
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value_2)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (aug ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n * cols) <= INT_MAX)) (PreH10 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= n)) (PreH16 : ((0 : Int) <= ((i * cols) + j))) (PreH17 : (((i * cols) + j) < (n * cols))) (PreH18 : ((0 : Int) <= ((i * cols) + n))) (PreH19 : (((i * cols) + n) < (n * cols))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix)) (PreH22 : (mat_mod modulus n cols original_matrix)) (PreH23 : (rep_vector solution_entries n solution)) (PreH24 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z ( &( "sum" ) ) ((dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) + (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int))))))
  ** (store_Z ( &( "product" ) ) (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int)))))
  ** (store_Z p modulus)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  EX product_value : Int, EX residue_value_2 : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((0 : Int) <= ((i * cols) + (j + 1))) ” &&
  “ (((i * cols) + (j + 1)) < (n * cols)) ” &&
  “ ((0 : Int) <= ((i * cols) + n)) ” &&
  “ (((i * cols) + n) < (n * cols)) ” &&
  “ (result = 1) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) ((j + 1))))
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value_2)
)

noncomputable def check_solution_mod_gmp_entail_wit_6_1 : Prop :=
  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value < ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (-1))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row_2 : Int), ((((0 : Int) <= row_2) ∧ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Int) (((row_2 * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  EX sum_value : Int, EX product_value_2 : Int, EX residue_value : Int, EX row : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < (i + 1)) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value_2)
  ** (store_Z ( &( "residue" ) ) residue_value)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value < ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (-1))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row_2 : Int), ((((0 : Int) <= row_2) ∧ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Int) (((row_2 * cols) + n)) (original_entries) ((0 : Int)))))) ,
  TT && emp 
|--
  EX row : Int,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < (i + 1)) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * (n + 1)) + n)) (original_entries) ((0 : Int))))) ”
  &&  emp
)

noncomputable def check_solution_mod_gmp_entail_wit_6_2 : Prop :=
  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value > ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = 1)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row_2 : Int), ((((0 : Int) <= row_2) ∧ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Int) (((row_2 * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  EX sum_value : Int, EX product_value_2 : Int, EX residue_value : Int, EX row : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < (i + 1)) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value_2)
  ** (store_Z ( &( "residue" ) ) residue_value)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (normalized_value > ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = 1)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row_2 : Int), ((((0 : Int) <= row_2) ∧ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Int) (((row_2 * cols) + n)) (original_entries) ((0 : Int)))))) ,
  TT && emp 
|--
  EX row : Int,
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < (i + 1)) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * (n + 1)) + n)) (original_entries) ((0 : Int))))) ”
  &&  emp
)

noncomputable def check_solution_mod_gmp_entail_wit_6_3 : Prop :=
  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (normalized_value = ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  EX sum_value : Int, EX product_value_2 : Int, EX residue_value : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = 1) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < (i + 1))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value_2)
  ** (store_Z ( &( "residue" ) ) residue_value)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (normalized_value = ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  TT && emp 
|--
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < (i + 1))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * (n + 1)) + n)) (original_entries) ((0 : Int))))) ”
  &&  emp
)

noncomputable def check_solution_mod_gmp_entail_wit_6_3_split_goal_1 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (normalized_value = ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH5 : (j >= n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : ((0 : Int) < modulus)) (PreH13 : ((n * cols) <= INT_MAX)) (PreH14 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= n)) (PreH20 : ((0 : Int) <= ((i * cols) + j))) (PreH21 : (((i * cols) + j) < (n * cols))) (PreH22 : ((0 : Int) <= ((i * cols) + n))) (PreH23 : (((i * cols) + n) < (n * cols))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix)) (PreH26 : (mat_mod modulus n cols original_matrix)) (PreH27 : (rep_vector solution_entries n solution)) (PreH28 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  forall (row : Int), ((((0 : Int) <= row) ∧ (row < (i + 1))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * (n + 1)) + n)) (original_entries) ((0 : Int)))))

noncomputable def check_solution_mod_gmp_return_wit_1 : Prop :=
  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = (0 : Int))) (PreH18 : ((0 : Int) <= row)) (PreH19 : (row < i)) (PreH20 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
|--
  “ (result = (0 : Int)) ” &&
  “ ¬((aug_solution_mod modulus n original_matrix solution)) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = (0 : Int))) (PreH18 : ((0 : Int) <= row)) (PreH19 : (row < i)) (PreH20 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
|--
  “ ¬((aug_solution_mod modulus n original_matrix solution)) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
)

noncomputable def check_solution_mod_gmp_return_wit_1_split_goal_1 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = (0 : Int))) (PreH18 : ((0 : Int) <= row)) (PreH19 : (row < i)) (PreH20 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
|--
  “ ¬((aug_solution_mod modulus n original_matrix solution)) ”

noncomputable def check_solution_mod_gmp_return_wit_1_split_goal_spatial : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = (0 : Int))) (PreH18 : ((0 : Int) <= row)) (PreH19 : (row < i)) (PreH20 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
|--
  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)

noncomputable def check_solution_mod_gmp_return_wit_2 : Prop :=
  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = 1)) (PreH18 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
|--
  “ (result = 1) ” &&
  “ (aug_solution_mod modulus n original_matrix solution) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = 1)) (PreH18 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
|--
  “ (aug_solution_mod modulus n original_matrix solution) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
)

noncomputable def check_solution_mod_gmp_return_wit_2_split_goal_1 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = 1)) (PreH18 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
|--
  “ (aug_solution_mod modulus n original_matrix solution) ”

noncomputable def check_solution_mod_gmp_return_wit_2_split_goal_spatial : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = 1)) (PreH18 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
|--
  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)

noncomputable def check_solution_mod_gmp_return_wit_3 : Prop :=
  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (result = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = (0 : Int))) (PreH19 : ((0 : Int) <= row)) (PreH20 : (row < i)) (PreH21 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
|--
  “ (result = (0 : Int)) ” &&
  “ ¬((aug_solution_mod modulus n original_matrix solution)) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (result = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = (0 : Int))) (PreH19 : ((0 : Int) <= row)) (PreH20 : (row < i)) (PreH21 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
|--
  “ ¬((aug_solution_mod modulus n original_matrix solution)) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
)

noncomputable def check_solution_mod_gmp_return_wit_3_split_goal_1 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (result = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = (0 : Int))) (PreH19 : ((0 : Int) <= row)) (PreH20 : (row < i)) (PreH21 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
|--
  “ ¬((aug_solution_mod modulus n original_matrix solution)) ”

noncomputable def check_solution_mod_gmp_return_wit_3_split_goal_spatial : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (result = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = (0 : Int))) (PreH19 : ((0 : Int) <= row)) (PreH20 : (row < i)) (PreH21 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
|--
  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)

noncomputable def check_solution_mod_gmp_partial_solve_wit_1 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH6 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH7 : ((n * (n + 1)) <= INT_MAX)) (PreH8 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH11 : (mat_mod modulus n (n + 1) original_matrix)) (PreH12 : (rep_vector solution_entries n solution)) ,
  (UndefStructPred__mpz_struct ( &( "residue" ) ))
  ** (UndefStructPred__mpz_struct ( &( "product" ) ))
  ** (UndefStructPred__mpz_struct ( &( "sum" ) ))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
|--
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  ((&(( &( "sum" ) ) ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(( &( "sum" ) ) ->ₛ "_mp_size")) # Int |->_)
  ** ((&(( &( "sum" ) ) ->ₛ "_mp_d")) # Ptr |->_)
  ** (UndefStructPred__mpz_struct ( &( "residue" ) ))
  ** (UndefStructPred__mpz_struct ( &( "product" ) ))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)

noncomputable def check_solution_mod_gmp_partial_solve_wit_2 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH6 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH7 : ((n * (n + 1)) <= INT_MAX)) (PreH8 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH11 : (mat_mod modulus n (n + 1) original_matrix)) (PreH12 : (rep_vector solution_entries n solution)) ,
  (store_Z ( &( "sum" ) ) (0 : Int))
  ** (UndefStructPred__mpz_struct ( &( "residue" ) ))
  ** (UndefStructPred__mpz_struct ( &( "product" ) ))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
|--
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  ((&(( &( "product" ) ) ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(( &( "product" ) ) ->ₛ "_mp_size")) # Int |->_)
  ** ((&(( &( "product" ) ) ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z ( &( "sum" ) ) (0 : Int))
  ** (UndefStructPred__mpz_struct ( &( "residue" ) ))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)

noncomputable def check_solution_mod_gmp_partial_solve_wit_3 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : ((0 : Int) < modulus)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH6 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH7 : ((n * (n + 1)) <= INT_MAX)) (PreH8 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH11 : (mat_mod modulus n (n + 1) original_matrix)) (PreH12 : (rep_vector solution_entries n solution)) ,
  (store_Z ( &( "product" ) ) (0 : Int))
  ** (store_Z ( &( "sum" ) ) (0 : Int))
  ** (UndefStructPred__mpz_struct ( &( "residue" ) ))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)
|--
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  ((&(( &( "residue" ) ) ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_size")) # Int |->_)
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z ( &( "product" ) ) (0 : Int))
  ** (store_Z ( &( "sum" ) ) (0 : Int))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)

noncomputable def check_solution_mod_gmp_partial_solve_wit_4 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (result ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = 1)) (PreH19 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (result ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = 1) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)

noncomputable def check_solution_mod_gmp_partial_solve_wit_5 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (aug ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n * cols) <= INT_MAX)) (PreH10 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= n)) (PreH16 : ((0 : Int) <= ((i * cols) + j))) (PreH17 : (((i * cols) + j) < (n * cols))) (PreH18 : ((0 : Int) <= ((i * cols) + n))) (PreH19 : (((i * cols) + n) < (n * cols))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix)) (PreH22 : (mat_mod modulus n cols original_matrix)) (PreH23 : (rep_vector solution_entries n solution)) (PreH24 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (j < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= ((i * cols) + j)) ” &&
  “ (((i * cols) + j) < (n * cols)) ” &&
  “ ((0 : Int) <= ((i * cols) + n)) ” &&
  “ (((i * cols) + n) < (n * cols)) ” &&
  “ (result = 1) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z ( &( "product" ) ) product_value)
  ** (store_Z (aug + (((i * cols) + j) * sizeof(struct "__mpz_struct"))) ((@Znth Int) (((i * cols) + j)) (original_entries) ((0 : Int))))
  ** (store_Z (x + (j * sizeof(struct "__mpz_struct"))) ((@Znth Int) (j) (solution_entries) ((0 : Int))))
  ** (mpz_missing_i x j (0 : Int) n solution_entries)
  ** (mpz_missing_i aug ((i * cols) + j) (0 : Int) (n * cols) original_entries)
  ** (store_Z p modulus)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z ( &( "residue" ) ) residue_value)

noncomputable def check_solution_mod_gmp_partial_solve_wit_6 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (aug ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n * cols) <= INT_MAX)) (PreH10 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= n)) (PreH16 : ((0 : Int) <= ((i * cols) + j))) (PreH17 : (((i * cols) + j) < (n * cols))) (PreH18 : ((0 : Int) <= ((i * cols) + n))) (PreH19 : (((i * cols) + n) < (n * cols))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix)) (PreH22 : (mat_mod modulus n cols original_matrix)) (PreH23 : (rep_vector solution_entries n solution)) (PreH24 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) (((@Znth Int) (((i * cols) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int)))))
  ** (store_Z p modulus)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (( &( "sum" ) ) = ( &( "sum" ) )) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= ((i * cols) + j)) ” &&
  “ (((i * cols) + j) < (n * cols)) ” &&
  “ ((0 : Int) <= ((i * cols) + n)) ” &&
  “ (((i * cols) + n) < (n * cols)) ” &&
  “ (result = 1) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z ( &( "product" ) ) (((@Znth Int) (((i * (n + 1)) + j)) (original_entries) ((0 : Int))) * ((@Znth Int) (j) (solution_entries) ((0 : Int)))))
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z p modulus)
  ** (store_Z ( &( "residue" ) ) residue_value)

noncomputable def check_solution_mod_gmp_partial_solve_wit_7_pure : Prop :=
  (
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (aug ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n * cols) <= INT_MAX)) (PreH10 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= n)) (PreH16 : ((0 : Int) <= ((i * cols) + j))) (PreH17 : (((i * cols) + j) < (n * cols))) (PreH18 : ((0 : Int) <= ((i * cols) + n))) (PreH19 : (((i * cols) + n) < (n * cols))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix)) (PreH22 : (mat_mod modulus n cols original_matrix)) (PreH23 : (rep_vector solution_entries n solution)) (PreH24 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (( &( "residue" ) ) ≠ (0 : Int)) ”
) ∨
(
forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (result <= 1)) (PreH2 : (result >= (0 : Int))) (PreH3 : (i <= INT_MAX)) (PreH4 : (cols <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (cols >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j >= n)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 256)) (PreH12 : (cols = (n + 1))) (PreH13 : (p ≠ (0 : Int))) (PreH14 : (aug ≠ (0 : Int))) (PreH15 : (x ≠ (0 : Int))) (PreH16 : ((0 : Int) < modulus)) (PreH17 : ((n * cols) <= INT_MAX)) (PreH18 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH19 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= n)) (PreH24 : ((0 : Int) <= ((i * cols) + j))) (PreH25 : (((i * cols) + j) < (n * cols))) (PreH26 : ((0 : Int) <= ((i * cols) + n))) (PreH27 : (((i * cols) + n) < (n * cols))) (PreH28 : (result = 1)) (PreH29 : (rep_matrix original_entries n cols original_matrix)) (PreH30 : (mat_mod modulus n cols original_matrix)) (PreH31 : (rep_vector solution_entries n solution)) (PreH32 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (( &( "residue" ) ) ≠ (0 : Int)) ”
)

noncomputable def check_solution_mod_gmp_partial_solve_wit_7_pure_split_goal_1 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (result <= 1)) (PreH2 : (result >= (0 : Int))) (PreH3 : (i <= INT_MAX)) (PreH4 : (cols <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (cols >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j >= n)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 256)) (PreH12 : (cols = (n + 1))) (PreH13 : (p ≠ (0 : Int))) (PreH14 : (aug ≠ (0 : Int))) (PreH15 : (x ≠ (0 : Int))) (PreH16 : ((0 : Int) < modulus)) (PreH17 : ((n * cols) <= INT_MAX)) (PreH18 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH19 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i < n)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= n)) (PreH24 : ((0 : Int) <= ((i * cols) + j))) (PreH25 : (((i * cols) + j) < (n * cols))) (PreH26 : ((0 : Int) <= ((i * cols) + n))) (PreH27 : (((i * cols) + n) < (n * cols))) (PreH28 : (result = 1)) (PreH29 : (rep_matrix original_entries n cols original_matrix)) (PreH30 : (mat_mod modulus n cols original_matrix)) (PreH31 : (rep_vector solution_entries n solution)) (PreH32 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result" ) )) # Bool |-> (result))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (( &( "residue" ) ) ≠ (0 : Int)) ”

noncomputable def check_solution_mod_gmp_partial_solve_wit_7_aux : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : (p ≠ (0 : Int))) (PreH6 : (aug ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n * cols) <= INT_MAX)) (PreH10 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= n)) (PreH16 : ((0 : Int) <= ((i * cols) + j))) (PreH17 : (((i * cols) + j) < (n * cols))) (PreH18 : ((0 : Int) <= ((i * cols) + n))) (PreH19 : (((i * cols) + n) < (n * cols))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix)) (PreH22 : (mat_mod modulus n cols original_matrix)) (PreH23 : (rep_vector solution_entries n solution)) (PreH24 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (( &( "residue" ) ) ≠ (0 : Int)) ” &&
  “ (modulus > (0 : Int)) ” &&
  “ (j >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= ((i * cols) + j)) ” &&
  “ (((i * cols) + j) < (n * cols)) ” &&
  “ ((0 : Int) <= ((i * cols) + n)) ” &&
  “ (((i * cols) + n) < (n * cols)) ” &&
  “ (result = 1) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z ( &( "residue" ) ) residue_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)

noncomputable def check_solution_mod_gmp_partial_solve_wit_7 : Prop := check_solution_mod_gmp_partial_solve_wit_7_pure -> check_solution_mod_gmp_partial_solve_wit_7_aux

noncomputable def check_solution_mod_gmp_partial_solve_wit_8 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (product_value : Int) (cols : Int) (i : Int) (j : Int) (result : Int) (normalized_value : Int) ,
forall (PreH1 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value)) (PreH2 : (j >= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : (p ≠ (0 : Int))) (PreH7 : (aug ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n * cols) <= INT_MAX)) (PreH11 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH12 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= n)) (PreH17 : ((0 : Int) <= ((i * cols) + j))) (PreH18 : (((i * cols) + j) < (n * cols))) (PreH19 : ((0 : Int) <= ((i * cols) + n))) (PreH20 : (((i * cols) + n) < (n * cols))) (PreH21 : (result = 1)) (PreH22 : (rep_matrix original_entries n cols original_matrix)) (PreH23 : (mat_mod modulus n cols original_matrix)) (PreH24 : (rep_vector solution_entries n solution)) (PreH25 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)) normalized_value) ” &&
  “ (j >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= ((i * cols) + j)) ” &&
  “ (((i * cols) + j) < (n * cols)) ” &&
  “ ((0 : Int) <= ((i * cols) + n)) ” &&
  “ (((i * cols) + n) < (n * cols)) ” &&
  “ (result = 1) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z ( &( "residue" ) ) normalized_value)
  ** (store_Z (aug + (((i * cols) + n) * sizeof(struct "__mpz_struct"))) ((@Znth Int) (((i * cols) + n)) (original_entries) ((0 : Int))))
  ** (mpz_missing_i aug ((i * cols) + n) (0 : Int) (n * cols) original_entries)
  ** (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) ((0 : Int)) (j)))
  ** (store_Z p modulus)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "product" ) ) product_value)

noncomputable def check_solution_mod_gmp_partial_solve_wit_9 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = (0 : Int))) (PreH18 : ((0 : Int) <= row)) (PreH19 : (row < i)) (PreH20 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (i >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = (0 : Int)) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < i) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z ( &( "residue" ) ) residue_value)
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)

noncomputable def check_solution_mod_gmp_partial_solve_wit_10 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = 1)) (PreH18 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (i >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = 1) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z ( &( "residue" ) ) residue_value)
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)

noncomputable def check_solution_mod_gmp_partial_solve_wit_11 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (residue_value : Int) (cols : Int) (i : Int) (result : Int) (row : Int) ,
forall (PreH1 : (result = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = (0 : Int))) (PreH19 : ((0 : Int) <= row)) (PreH20 : (row < i)) (PreH21 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
  ** (store_Z ( &( "residue" ) ) residue_value)
|--
  “ (result = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = (0 : Int)) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < i) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z ( &( "residue" ) ) residue_value)
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)

noncomputable def check_solution_mod_gmp_partial_solve_wit_12 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (cols : Int) (i : Int) (result : Int) (row : Int) (size : Int) (capacity : Int) (limbs_ptr : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = (0 : Int))) (PreH18 : ((0 : Int) <= row)) (PreH19 : (row < i)) (PreH20 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((&(( &( "residue" ) ) ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ (i >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = (0 : Int)) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < i) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z ( &( "product" ) ) product_value)
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)

noncomputable def check_solution_mod_gmp_partial_solve_wit_13 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (cols : Int) (i : Int) (result : Int) (size : Int) (capacity : Int) (limbs_ptr : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = 1)) (PreH18 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((&(( &( "residue" ) ) ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ (i >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = 1) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z ( &( "product" ) ) product_value)
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)

noncomputable def check_solution_mod_gmp_partial_solve_wit_14 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (product_value : Int) (cols : Int) (i : Int) (result : Int) (row : Int) (size : Int) (capacity : Int) (limbs_ptr : Int) ,
forall (PreH1 : (result = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = (0 : Int))) (PreH19 : ((0 : Int) <= row)) (PreH20 : (row < i)) (PreH21 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((&(( &( "residue" ) ) ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
  ** (store_Z ( &( "product" ) ) product_value)
|--
  “ (result = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = (0 : Int)) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < i) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z ( &( "product" ) ) product_value)
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)

noncomputable def check_solution_mod_gmp_partial_solve_wit_15 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (cols : Int) (i : Int) (result : Int) (row : Int) (size : Int) (capacity : Int) (limbs_ptr : Int) (size_2 : Int) (capacity_2 : Int) (limbs_ptr_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = (0 : Int))) (PreH18 : ((0 : Int) <= row)) (PreH19 : (row < i)) (PreH20 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((&(( &( "product" ) ) ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(( &( "product" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity_2))
  ** ((&(( &( "product" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr_2))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
|--
  “ (i >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = (0 : Int)) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < i) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z ( &( "sum" ) ) sum_value)
  ** ((&(( &( "product" ) ) ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(( &( "product" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity_2))
  ** ((&(( &( "product" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr_2))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)

noncomputable def check_solution_mod_gmp_partial_solve_wit_16 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (cols : Int) (i : Int) (result : Int) (size : Int) (capacity : Int) (limbs_ptr : Int) (size_2 : Int) (capacity_2 : Int) (limbs_ptr_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (p ≠ (0 : Int))) (PreH8 : ((0 : Int) < modulus)) (PreH9 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH10 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH11 : ((n * cols) <= INT_MAX)) (PreH12 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix)) (PreH15 : (mat_mod modulus n cols original_matrix)) (PreH16 : (rep_vector solution_entries n solution)) (PreH17 : (result = 1)) (PreH18 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((&(( &( "product" ) ) ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(( &( "product" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity_2))
  ** ((&(( &( "product" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr_2))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
|--
  “ (i >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = 1) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z ( &( "sum" ) ) sum_value)
  ** ((&(( &( "product" ) ) ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(( &( "product" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity_2))
  ** ((&(( &( "product" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr_2))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)

noncomputable def check_solution_mod_gmp_partial_solve_wit_17 : Prop :=
  forall (original_matrix : matrix) (solution : vector) (original_entries : (List Int)) (solution_entries : (List Int)) (modulus : Int) (n : Int) (p : Int) (aug : Int) (x : Int) (sum_value : Int) (cols : Int) (i : Int) (result : Int) (row : Int) (size : Int) (capacity : Int) (limbs_ptr : Int) (size_2 : Int) (capacity_2 : Int) (limbs_ptr_2 : Int) ,
forall (PreH1 : (result = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (p ≠ (0 : Int))) (PreH9 : ((0 : Int) < modulus)) (PreH10 : ((n > (0 : Int)) -> (aug ≠ (0 : Int)))) (PreH11 : ((n > (0 : Int)) -> (x ≠ (0 : Int)))) (PreH12 : ((n * cols) <= INT_MAX)) (PreH13 : (((n * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix)) (PreH16 : (mat_mod modulus n cols original_matrix)) (PreH17 : (rep_vector solution_entries n solution)) (PreH18 : (result = (0 : Int))) (PreH19 : ((0 : Int) <= row)) (PreH20 : (row < i)) (PreH21 : ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int)))))) ,
  ((&(( &( "product" ) ) ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(( &( "product" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity_2))
  ** ((&(( &( "product" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr_2))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)
  ** (store_Z ( &( "sum" ) ) sum_value)
|--
  “ (result = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (cols = (n + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * cols) <= INT_MAX) ” &&
  “ (((n * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n cols original_matrix) ” &&
  “ (mat_mod modulus n cols original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ” &&
  “ (result = (0 : Int)) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < i) ” &&
  “ ¬((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Int) (((row * cols) + n)) (original_entries) ((0 : Int))))) ”
  &&  (store_Z ( &( "sum" ) ) sum_value)
  ** ((&(( &( "product" ) ) ->ₛ "_mp_size")) # Int |-> (size_2))
  ** ((&(( &( "product" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity_2))
  ** ((&(( &( "product" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr_2))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(( &( "residue" ) ) ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (store_Z p modulus)
  ** (mpz_array aug (n * cols) original_entries)
  ** (mpz_array x n solution_entries)


structure VC_Correct : Type where
  proof_of_check_solution_mod_gmp_safety_wit_1 : check_solution_mod_gmp_safety_wit_1
  proof_of_check_solution_mod_gmp_safety_wit_2 : check_solution_mod_gmp_safety_wit_2
  proof_of_check_solution_mod_gmp_safety_wit_3 : check_solution_mod_gmp_safety_wit_3
  proof_of_check_solution_mod_gmp_safety_wit_4 : check_solution_mod_gmp_safety_wit_4
  proof_of_check_solution_mod_gmp_safety_wit_5 : check_solution_mod_gmp_safety_wit_5
  proof_of_check_solution_mod_gmp_safety_wit_6 : check_solution_mod_gmp_safety_wit_6
  proof_of_check_solution_mod_gmp_safety_wit_7 : check_solution_mod_gmp_safety_wit_7
  proof_of_check_solution_mod_gmp_safety_wit_8 : check_solution_mod_gmp_safety_wit_8
  proof_of_check_solution_mod_gmp_safety_wit_9 : check_solution_mod_gmp_safety_wit_9
  proof_of_check_solution_mod_gmp_safety_wit_10 : check_solution_mod_gmp_safety_wit_10
  proof_of_check_solution_mod_gmp_safety_wit_11 : check_solution_mod_gmp_safety_wit_11
  proof_of_check_solution_mod_gmp_safety_wit_12 : check_solution_mod_gmp_safety_wit_12
  proof_of_check_solution_mod_gmp_safety_wit_13 : check_solution_mod_gmp_safety_wit_13
  proof_of_check_solution_mod_gmp_safety_wit_14 : check_solution_mod_gmp_safety_wit_14
  proof_of_check_solution_mod_gmp_safety_wit_15 : check_solution_mod_gmp_safety_wit_15
  proof_of_check_solution_mod_gmp_safety_wit_16 : check_solution_mod_gmp_safety_wit_16
  proof_of_check_solution_mod_gmp_safety_wit_17 : check_solution_mod_gmp_safety_wit_17
  proof_of_check_solution_mod_gmp_safety_wit_18 : check_solution_mod_gmp_safety_wit_18
  proof_of_check_solution_mod_gmp_safety_wit_19 : check_solution_mod_gmp_safety_wit_19
  proof_of_check_solution_mod_gmp_safety_wit_20 : check_solution_mod_gmp_safety_wit_20
  proof_of_check_solution_mod_gmp_safety_wit_21 : check_solution_mod_gmp_safety_wit_21
  proof_of_check_solution_mod_gmp_safety_wit_22 : check_solution_mod_gmp_safety_wit_22
  proof_of_check_solution_mod_gmp_safety_wit_23 : check_solution_mod_gmp_safety_wit_23
  proof_of_check_solution_mod_gmp_safety_wit_24 : check_solution_mod_gmp_safety_wit_24
  proof_of_check_solution_mod_gmp_safety_wit_25 : check_solution_mod_gmp_safety_wit_25
  proof_of_check_solution_mod_gmp_safety_wit_26 : check_solution_mod_gmp_safety_wit_26
  proof_of_check_solution_mod_gmp_entail_wit_2_1 : check_solution_mod_gmp_entail_wit_2_1
  proof_of_check_solution_mod_gmp_entail_wit_2_2 : check_solution_mod_gmp_entail_wit_2_2
  proof_of_check_solution_mod_gmp_entail_wit_2_3 : check_solution_mod_gmp_entail_wit_2_3
  proof_of_check_solution_mod_gmp_entail_wit_2_4 : check_solution_mod_gmp_entail_wit_2_4
  proof_of_check_solution_mod_gmp_entail_wit_3_1 : check_solution_mod_gmp_entail_wit_3_1
  proof_of_check_solution_mod_gmp_entail_wit_3_2 : check_solution_mod_gmp_entail_wit_3_2
  proof_of_check_solution_mod_gmp_partial_solve_wit_1 : check_solution_mod_gmp_partial_solve_wit_1
  proof_of_check_solution_mod_gmp_partial_solve_wit_2 : check_solution_mod_gmp_partial_solve_wit_2
  proof_of_check_solution_mod_gmp_partial_solve_wit_3 : check_solution_mod_gmp_partial_solve_wit_3
  proof_of_check_solution_mod_gmp_partial_solve_wit_4 : check_solution_mod_gmp_partial_solve_wit_4
  proof_of_check_solution_mod_gmp_partial_solve_wit_5 : check_solution_mod_gmp_partial_solve_wit_5
  proof_of_check_solution_mod_gmp_partial_solve_wit_6 : check_solution_mod_gmp_partial_solve_wit_6
  proof_of_check_solution_mod_gmp_partial_solve_wit_7 : check_solution_mod_gmp_partial_solve_wit_7
  proof_of_check_solution_mod_gmp_partial_solve_wit_8 : check_solution_mod_gmp_partial_solve_wit_8
  proof_of_check_solution_mod_gmp_partial_solve_wit_9 : check_solution_mod_gmp_partial_solve_wit_9
  proof_of_check_solution_mod_gmp_partial_solve_wit_10 : check_solution_mod_gmp_partial_solve_wit_10
  proof_of_check_solution_mod_gmp_partial_solve_wit_11 : check_solution_mod_gmp_partial_solve_wit_11
  proof_of_check_solution_mod_gmp_partial_solve_wit_12 : check_solution_mod_gmp_partial_solve_wit_12
  proof_of_check_solution_mod_gmp_partial_solve_wit_13 : check_solution_mod_gmp_partial_solve_wit_13
  proof_of_check_solution_mod_gmp_partial_solve_wit_14 : check_solution_mod_gmp_partial_solve_wit_14
  proof_of_check_solution_mod_gmp_partial_solve_wit_15 : check_solution_mod_gmp_partial_solve_wit_15
  proof_of_check_solution_mod_gmp_partial_solve_wit_16 : check_solution_mod_gmp_partial_solve_wit_16
  proof_of_check_solution_mod_gmp_partial_solve_wit_17 : check_solution_mod_gmp_partial_solve_wit_17
  proof_of_check_solution_mod_gmp_entail_wit_1 : check_solution_mod_gmp_entail_wit_1
  proof_of_check_solution_mod_gmp_entail_wit_4 : check_solution_mod_gmp_entail_wit_4
  proof_of_check_solution_mod_gmp_entail_wit_5 : check_solution_mod_gmp_entail_wit_5
  proof_of_check_solution_mod_gmp_entail_wit_6_1 : check_solution_mod_gmp_entail_wit_6_1
  proof_of_check_solution_mod_gmp_entail_wit_6_2 : check_solution_mod_gmp_entail_wit_6_2
  proof_of_check_solution_mod_gmp_entail_wit_6_3 : check_solution_mod_gmp_entail_wit_6_3
  proof_of_check_solution_mod_gmp_return_wit_1 : check_solution_mod_gmp_return_wit_1
  proof_of_check_solution_mod_gmp_return_wit_2 : check_solution_mod_gmp_return_wit_2
  proof_of_check_solution_mod_gmp_return_wit_3 : check_solution_mod_gmp_return_wit_3
  proof_of_check_solution_mod_gmp_partial_solve_wit_7_pure : check_solution_mod_gmp_partial_solve_wit_7_pure

end SimpleC.EE.test_code_verify.check_solution_mod_gmp_goal
