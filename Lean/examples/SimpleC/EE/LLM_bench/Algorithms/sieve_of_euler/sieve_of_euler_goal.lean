import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.sieve_of_euler.sieve_of_euler_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.sieve_of_euler.sieve_of_euler_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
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

noncomputable def get_prime_safety_wit_1 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (tot : Int) (prime : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (((@Zlength Int) (prime0)) = n)) ,
  ((( &( "z" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "flag" ) ) 46341)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** (intArray.seg prime 1 (n + 1) prime0)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def get_prime_safety_wit_2 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (tot : Int) (prime : Int) (flag_init : (List Int)) (z : Int) ,
forall (PreH1 : (z <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Int) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1))) (PreH7 : (((@Zlength Int) (flag_init)) = (z - 2))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (intArray.seg prime 1 (n + 1) prime0)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.seg ( &( "flag" ) ) 2 z flag_init)
  ** (intArray.undef_seg ( &( "flag" ) ) z (n + 1))
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def get_prime_safety_wit_3 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (tot : Int) (prime : Int) (flag_init : (List Int)) (z : Int) ,
forall (PreH1 : (z <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Int) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1))) (PreH7 : (((@Zlength Int) (flag_init)) = (z - 2))) ,
  (intArray.seg ( &( "flag" ) ) 2 (z + 1) (flag_init ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "flag" ) ) (z + 1) (n + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (intArray.seg prime 1 (n + 1) prime0)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ ((z + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (z + 1)) ”

noncomputable def get_prime_safety_wit_4 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (tot : Int) (prime : Int) (flag_init : (List Int)) (z : Int) ,
forall (PreH1 : (z <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Int) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1))) (PreH7 : (((@Zlength Int) (flag_init)) = (z - 2))) ,
  (intArray.seg ( &( "flag" ) ) 2 (z + 1) (flag_init ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "flag" ) ) (z + 1) (n + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** (intArray.seg prime 1 (n + 1) prime0)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def get_prime_safety_wit_5 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (tot : Int) (prime : Int) (flag_init : (List Int)) (z : Int) ,
forall (PreH1 : (z > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Int) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1))) (PreH7 : (((@Zlength Int) (flag_init)) = (z - 2))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** (intArray.seg prime 1 (n + 1) prime0)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.seg ( &( "flag" ) ) 2 z flag_init)
  ** (intArray.undef_seg ( &( "flag" ) ) z (n + 1))
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def get_prime_safety_wit_6 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (prime : Int) (flag_init : (List Int)) (z : Int) ,
forall (PreH1 : (z > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Int) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1))) (PreH7 : (((@Zlength Int) (flag_init)) = (z - 2))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "tot" ) )) # Int |-> ((0 : Int)))
  ** (intArray.seg prime 1 (n + 1) prime0)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.seg ( &( "flag" ) ) 2 z flag_init)
  ** (intArray.undef_seg ( &( "flag" ) ) z (n + 1))
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def get_prime_safety_wit_7 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (prime : Int) (flag_l : (List Int)) (tot : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (tot = (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (EulerInitPrefix n i flag_l)) (PreH8 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH9 : (((@Zlength Int) (prime0)) = n)) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) ((@replace_Znth Int) ((i - 2)) (i) (flag_l)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime0)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def get_prime_safety_wit_8 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (prime : Int) (flag_l : (List Int)) (tot : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (tot = (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (EulerInitPrefix n i flag_l)) (PreH8 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH9 : (((@Zlength Int) (prime0)) = n)) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) ((@replace_Znth Int) ((i - 2)) (i) (flag_l)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def get_prime_safety_wit_9 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (prime : Int) (flag_l : (List Int)) (tot : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (tot = (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (EulerInitPrefix n i flag_l)) (PreH8 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH9 : (((@Zlength Int) (prime0)) = n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime0)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def get_prime_safety_wit_10 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  “ ((tot + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (tot + 1)) ”

noncomputable def get_prime_safety_wit_11 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def get_prime_safety_wit_12 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.seg prime 1 (n + 1) ((@replace_Znth Int) (((tot + 1) - 1)) (i) (prime_l)))
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> ((tot + 1)))
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def get_prime_safety_wit_13 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) ≠ i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def get_prime_safety_wit_14 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : (EulerInnerState n i j tot flag_l prime_l)) (PreH10 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH11 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH12 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH13 : (((@Zlength Int) (prime_l)) = n)) (PreH14 : (tot < (i + 1))) ,
  (intArray.seg prime 1 (n + 1) prime_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ ((i * (Znth (j - 1) prime_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * (Znth (j - 1) prime_l (0 : Int)))) ”

noncomputable def get_prime_safety_wit_15 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (j > tot)) (PreH2 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) ,
  (intArray.seg prime 1 (n + 1) prime_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ False ”

noncomputable def get_prime_safety_wit_16 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) ,
  (intArray.seg prime 1 (n + 1) prime_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ ((i * (Znth (j - 1) prime_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * (Znth (j - 1) prime_l (0 : Int)))) ”

noncomputable def get_prime_safety_wit_17 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH10 : (EulerInnerMarkedState n i j tot flag_l prime_l)) (PreH11 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH12 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH13 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH14 : (((@Zlength Int) (prime_l)) = n)) (PreH15 : (tot < (i + 1))) (PreH16 : (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot))) ,
  (intArray.seg prime 1 (n + 1) prime_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ ((i ≠ (INT_MIN)) ∨ ((Znth (j - 1) prime_l (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth (j - 1) prime_l (0 : Int)) ≠ (0 : Int)) ”

noncomputable def get_prime_safety_wit_18 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH10 : (EulerInnerMarkedState n i j tot flag_l prime_l)) (PreH11 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH12 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH13 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH14 : (((@Zlength Int) (prime_l)) = n)) (PreH15 : (tot < (i + 1))) (PreH16 : (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot))) ,
  (intArray.seg prime 1 (n + 1) prime_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def get_prime_safety_wit_19 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= (j + 1))) (PreH8 : ((j + 1) <= tot)) (PreH9 : (EulerInnerState n i (j + 1) tot flag_l prime_l)) (PreH10 : (2 <= (Znth j prime_l (0 : Int)))) (PreH11 : ((Znth j prime_l (0 : Int)) <= i)) (PreH12 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH13 : (((@Zlength Int) (prime_l)) = n)) (PreH14 : (tot < (i + 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def get_prime_safety_wit_20 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= (j + 1))) (PreH8 : ((j + 1) <= tot)) (PreH9 : (EulerInnerState n i (j + 1) tot flag_l prime_l)) (PreH10 : (2 <= (Znth j prime_l (0 : Int)))) (PreH11 : ((Znth j prime_l (0 : Int)) <= i)) (PreH12 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH13 : (((@Zlength Int) (prime_l)) = n)) (PreH14 : (tot < (i + 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def get_prime_safety_wit_21 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : ((i * (Znth (j - 1) prime_l (0 : Int))) > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : (EulerInnerState n i j tot flag_l prime_l)) (PreH11 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH12 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH13 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH14 : (((@Zlength Int) (prime_l)) = n)) (PreH15 : (tot < (i + 1))) ,
  (intArray.seg prime 1 (n + 1) prime_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def get_prime_safety_wit_22 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : ((i * (Znth (j - 1) prime_l (0 : Int))) > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : (EulerInnerState n i j tot flag_l prime_l)) (PreH11 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH12 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH13 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH14 : (((@Zlength Int) (prime_l)) = n)) (PreH15 : (tot < (i + 1))) ,
  (intArray.seg prime 1 (n + 1) prime_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def get_prime_safety_wit_23 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH10 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH11 : (EulerOuterState n (i + 1) tot flag_l prime_l)) (PreH12 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH13 : (((@Zlength Int) (prime_l)) = n)) (PreH14 : (2 <= (i + 1))) (PreH15 : ((i + 1) <= (n + 1))) (PreH16 : ((0 : Int) <= tot)) (PreH17 : (tot < (i + 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def get_prime_safety_wit_24 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH10 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH11 : (EulerOuterState n (i + 1) tot flag_l prime_l)) (PreH12 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH13 : (((@Zlength Int) (prime_l)) = n)) (PreH14 : (2 <= (i + 1))) (PreH15 : ((i + 1) <= (n + 1))) (PreH16 : ((0 : Int) <= tot)) (PreH17 : (tot < (i + 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "prime" ) )) # Ptr |-> (prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "tot" ) )) # Int |-> (tot))
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def get_prime_entail_wit_1 : Prop :=
  (
forall (prime0 : (List Int)) (n : Int) (prime : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (((@Zlength Int) (prime0)) = n)) ,
  (intArray.undef_full ( &( "flag" ) ) 46341)
  ** (intArray.seg prime 1 (n + 1) prime0)
|--
  EX flag_init : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (((@Zlength Int) (prime0)) = n) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (n + 1)) ” &&
  “ (((@Zlength Int) (flag_init)) = (2 - 2)) ”
  &&  (intArray.seg prime 1 (n + 1) prime0)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.seg ( &( "flag" ) ) 2 2 flag_init)
  ** (intArray.undef_seg ( &( "flag" ) ) 2 (n + 1))
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
) ∨
(
forall (prime0 : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (((@Zlength Int) (prime0)) = n)) ,
  (intArray.undef_full ( &( "flag" ) ) 46341)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (2 - 2)) ”
  &&  (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) 2 (n + 1))
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
)

noncomputable def get_prime_entail_wit_1_split_goal_1 : Prop :=
  forall (prime0 : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (((@Zlength Int) (prime0)) = n)) ,
  (intArray.undef_full ( &( "flag" ) ) 46341)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (2 - 2)) ”

noncomputable def get_prime_entail_wit_1_split_goal_spatial : Prop :=
  forall (prime0 : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (((@Zlength Int) (prime0)) = n)) ,
  (intArray.undef_full ( &( "flag" ) ) 46341)
|--
  (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) 2 (n + 1))
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)

noncomputable def get_prime_entail_wit_2 : Prop :=
  (
forall (prime0 : (List Int)) (n : Int) (prime : Int) (flag_init : (List Int)) (z : Int) ,
forall (PreH1 : (z <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Int) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1))) (PreH7 : (((@Zlength Int) (flag_init)) = (z - 2))) ,
  (intArray.seg ( &( "flag" ) ) 2 (z + 1) (flag_init ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "flag" ) ) (z + 1) (n + 1))
  ** (intArray.seg prime 1 (n + 1) prime0)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  EX flag_init_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (((@Zlength Int) (prime0)) = n) ” &&
  “ (2 <= (z + 1)) ” &&
  “ ((z + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (flag_init_2)) = ((z + 1) - 2)) ”
  &&  (intArray.seg prime 1 (n + 1) prime0)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.seg ( &( "flag" ) ) 2 (z + 1) flag_init_2)
  ** (intArray.undef_seg ( &( "flag" ) ) (z + 1) (n + 1))
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
) ∨
(
forall (prime0 : (List Int)) (n : Int) (flag_init : (List Int)) (z : Int) ,
forall (PreH1 : (z <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Int) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1))) (PreH7 : (((@Zlength Int) (flag_init)) = (z - 2))) ,
  TT && emp 
|--
  “ (((@Zlength Int) ((flag_init ++ ((0 : Int) :: (@List.nil Int))))) = ((z + 1) - 2)) ”
  &&  emp
)

noncomputable def get_prime_entail_wit_2_split_goal_1 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (flag_init : (List Int)) (z : Int) ,
forall (PreH1 : (z <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Int) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1))) (PreH7 : (((@Zlength Int) (flag_init)) = (z - 2))) ,
  (((@Zlength Int) ((flag_init ++ ((0 : Int) :: (@List.nil Int))))) = ((z + 1) - 2))

noncomputable def get_prime_entail_wit_3 : Prop :=
  (
forall (prime0 : (List Int)) (n : Int) (prime : Int) (flag_init : (List Int)) (z : Int) ,
forall (PreH1 : (z > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Int) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1))) (PreH7 : (((@Zlength Int) (flag_init)) = (z - 2))) ,
  (intArray.seg prime 1 (n + 1) prime0)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.seg ( &( "flag" ) ) 2 z flag_init)
  ** (intArray.undef_seg ( &( "flag" ) ) z (n + 1))
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  EX flag_l : (List Int),
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (n + 1)) ” &&
  “ (EulerInitPrefix n 2 flag_l) ” &&
  “ (((@Zlength Int) (flag_l)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime0)) = n) ”
  &&  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime0)
) ∨
(
forall (prime0 : (List Int)) (n : Int) (flag_init : (List Int)) (z : Int) ,
forall (PreH1 : (z > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Int) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1))) (PreH7 : (((@Zlength Int) (flag_init)) = (z - 2))) ,
  (intArray.seg ( &( "flag" ) ) 2 z flag_init)
|--
  EX flag_l : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (n + 1)) ” &&
  “ (EulerInitPrefix n 2 flag_l) ” &&
  “ (((@Zlength Int) (flag_l)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime0)) = n) ”
  &&  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
)

noncomputable def get_prime_entail_wit_4 : Prop :=
  (
forall (prime0 : (List Int)) (n : Int) (prime : Int) (flag_l : (List Int)) (tot : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (tot = (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (EulerInitPrefix n i flag_l)) (PreH8 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH9 : (((@Zlength Int) (prime0)) = n)) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) ((@replace_Znth Int) ((i - 2)) (i) (flag_l)))
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime0)
|--
  EX flag_l_2 : (List Int),
  “ (tot = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (EulerInitPrefix n (i + 1) flag_l_2) ” &&
  “ (((@Zlength Int) (flag_l_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime0)) = n) ”
  &&  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l_2)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime0)
) ∨
(
forall (prime0 : (List Int)) (n : Int) (flag_l : (List Int)) (tot : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (tot = (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (EulerInitPrefix n i flag_l)) (PreH8 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH9 : (((@Zlength Int) (prime0)) = n)) ,
  TT && emp 
|--
  “ (((@Zlength Int) (((@replace_Znth Int) ((i - 2)) (i) (flag_l)))) = (n - 1)) ” &&
  “ (EulerInitPrefix n (i + 1) ((@replace_Znth Int) ((i - 2)) (i) (flag_l))) ”
  &&  emp
)

noncomputable def get_prime_entail_wit_4_split_goal_1 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (flag_l : (List Int)) (tot : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (tot = (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (EulerInitPrefix n i flag_l)) (PreH8 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH9 : (((@Zlength Int) (prime0)) = n)) ,
  (((@Zlength Int) (((@replace_Znth Int) ((i - 2)) (i) (flag_l)))) = (n - 1))

noncomputable def get_prime_entail_wit_4_split_goal_2 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (flag_l : (List Int)) (tot : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (tot = (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (EulerInitPrefix n i flag_l)) (PreH8 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH9 : (((@Zlength Int) (prime0)) = n)) ,
  (EulerInitPrefix n (i + 1) ((@replace_Znth Int) ((i - 2)) (i) (flag_l)))

noncomputable def get_prime_entail_wit_5 : Prop :=
  (
forall (prime0 : (List Int)) (n : Int) (prime : Int) (flag_l : (List Int)) (tot : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (tot = (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (EulerInitPrefix n i flag_l)) (PreH8 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH9 : (((@Zlength Int) (prime0)) = n)) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime0)
|--
  EX flag_l_2 : (List Int), EX prime_l : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (n + 1)) ” &&
  “ ((0 : Int) <= tot) ” &&
  “ (tot < 2) ” &&
  “ (EulerOuterState n 2 tot flag_l_2 prime_l) ” &&
  “ (((@Zlength Int) (flag_l_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l)) = n) ”
  &&  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l_2)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
) ∨
(
forall (prime0 : (List Int)) (n : Int) (flag_l : (List Int)) (tot : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (tot = (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (EulerInitPrefix n i flag_l)) (PreH8 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH9 : (((@Zlength Int) (prime0)) = n)) ,
  TT && emp 
|--
  “ (EulerOuterState n 2 (0 : Int) flag_l prime0) ”
  &&  emp
)

noncomputable def get_prime_entail_wit_5_split_goal_1 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (flag_l : (List Int)) (tot : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (tot = (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (EulerInitPrefix n i flag_l)) (PreH8 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH9 : (((@Zlength Int) (prime0)) = n)) ,
  (EulerOuterState n 2 (0 : Int) flag_l prime0)

noncomputable def get_prime_entail_wit_6_1 : Prop :=
  (
forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  (intArray.seg prime 1 (n + 1) ((@replace_Znth Int) (((tot + 1) - 1)) (i) (prime_l)))
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  EX flag_l_2 : (List Int), EX prime_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= (tot + 1)) ” &&
  “ ((tot + 1) <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (tot + 1)) ” &&
  “ (EulerInnerState n i 1 (tot + 1) flag_l_2 prime_l_2) ” &&
  “ (2 <= (Znth (1 - 1) prime_l_2 (0 : Int))) ” &&
  “ ((Znth (1 - 1) prime_l_2 (0 : Int)) <= i) ” &&
  “ (((@Zlength Int) (flag_l_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l_2)) = n) ” &&
  “ ((tot + 1) < (i + 1)) ”
  &&  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l_2)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l_2)
) ∨
(
forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  TT && emp 
|--
  “ (((@Zlength Int) (((@replace_Znth Int) (((tot + 1) - 1)) (i) (prime_l)))) = n) ” &&
  “ ((Znth (1 - 1) ((@replace_Znth Int) (((tot + 1) - 1)) (i) (prime_l)) (0 : Int)) <= i) ” &&
  “ (2 <= (Znth (1 - 1) ((@replace_Znth Int) (((tot + 1) - 1)) (i) (prime_l)) (0 : Int))) ” &&
  “ (EulerInnerState n i 1 (tot + 1) flag_l ((@replace_Znth Int) (((tot + 1) - 1)) (i) (prime_l))) ”
  &&  emp
)

noncomputable def get_prime_entail_wit_6_1_split_goal_1 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((tot + 1) - 1)) (i) (prime_l)))) = n)

noncomputable def get_prime_entail_wit_6_1_split_goal_2 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  ((Znth (1 - 1) ((@replace_Znth Int) (((tot + 1) - 1)) (i) (prime_l)) (0 : Int)) <= i)

noncomputable def get_prime_entail_wit_6_1_split_goal_3 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  (2 <= (Znth (1 - 1) ((@replace_Znth Int) (((tot + 1) - 1)) (i) (prime_l)) (0 : Int)))

noncomputable def get_prime_entail_wit_6_1_split_goal_4 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  (EulerInnerState n i 1 (tot + 1) flag_l ((@replace_Znth Int) (((tot + 1) - 1)) (i) (prime_l)))

noncomputable def get_prime_entail_wit_6_2 : Prop :=
  (
forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) ≠ i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  EX flag_l_2 : (List Int), EX prime_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= tot) ” &&
  “ (tot <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= tot) ” &&
  “ (EulerInnerState n i 1 tot flag_l_2 prime_l_2) ” &&
  “ (2 <= (Znth (1 - 1) prime_l_2 (0 : Int))) ” &&
  “ ((Znth (1 - 1) prime_l_2 (0 : Int)) <= i) ” &&
  “ (((@Zlength Int) (flag_l_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l_2)) = n) ” &&
  “ (tot < (i + 1)) ”
  &&  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l_2)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l_2)
) ∨
(
forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) ≠ i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  TT && emp 
|--
  “ ((Znth (1 - 1) prime_l (0 : Int)) <= i) ” &&
  “ (2 <= (Znth (1 - 1) prime_l (0 : Int))) ” &&
  “ (EulerInnerState n i 1 tot flag_l prime_l) ” &&
  “ (1 <= tot) ” &&
  “ (1 <= tot) ”
  &&  emp
)

noncomputable def get_prime_entail_wit_6_2_split_goal_1 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) ≠ i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  ((Znth (1 - 1) prime_l (0 : Int)) <= i)

noncomputable def get_prime_entail_wit_6_2_split_goal_2 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) ≠ i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  (2 <= (Znth (1 - 1) prime_l (0 : Int)))

noncomputable def get_prime_entail_wit_6_2_split_goal_3 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) ≠ i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  (EulerInnerState n i 1 tot flag_l prime_l)

noncomputable def get_prime_entail_wit_6_2_split_goal_4 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) ≠ i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  (1 <= tot)

noncomputable def get_prime_entail_wit_6_2_split_goal_5 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) ≠ i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  (1 <= tot)

noncomputable def get_prime_entail_wit_7 : Prop :=
  (
forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) ((@replace_Znth Int) (((i * (Znth (j - 1) prime_l (0 : Int))) - 2)) ((Znth (j - 1) prime_l (0 : Int))) (flag_l)))
  ** (intArray.seg prime 1 (n + 1) prime_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  EX flag_l_2 : (List Int), EX prime_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= tot) ” &&
  “ (tot <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= tot) ” &&
  “ ((i * (Znth (j - 1) prime_l_2 (0 : Int))) <= n) ” &&
  “ (EulerInnerMarkedState n i j tot flag_l_2 prime_l_2) ” &&
  “ (2 <= (Znth (j - 1) prime_l_2 (0 : Int))) ” &&
  “ ((Znth (j - 1) prime_l_2 (0 : Int)) <= i) ” &&
  “ (((@Zlength Int) (flag_l_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l_2)) = n) ” &&
  “ (tot < (i + 1)) ” &&
  “ (¬((Z.divide (Znth (j - 1) prime_l_2 (0 : Int)) i)) -> ((j + 1) <= tot)) ”
  &&  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l_2)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l_2)
) ∨
(
forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) ,
  TT && emp 
|--
  “ (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((i * (Znth (j - 1) prime_l (0 : Int))) - 2)) ((Znth (j - 1) prime_l (0 : Int))) (flag_l)))) = (n - 1)) ” &&
  “ (EulerInnerMarkedState n i j tot ((@replace_Znth Int) (((i * (Znth (j - 1) prime_l (0 : Int))) - 2)) ((Znth (j - 1) prime_l (0 : Int))) (flag_l)) prime_l) ”
  &&  emp
)

noncomputable def get_prime_entail_wit_7_split_goal_1 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) ,
  (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot))

noncomputable def get_prime_entail_wit_7_split_goal_2 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) ,
  (((@Zlength Int) (((@replace_Znth Int) (((i * (Znth (j - 1) prime_l (0 : Int))) - 2)) ((Znth (j - 1) prime_l (0 : Int))) (flag_l)))) = (n - 1))

noncomputable def get_prime_entail_wit_7_split_goal_3 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) ,
  (EulerInnerMarkedState n i j tot ((@replace_Znth Int) (((i * (Znth (j - 1) prime_l (0 : Int))) - 2)) ((Znth (j - 1) prime_l (0 : Int))) (flag_l)) prime_l)

noncomputable def get_prime_entail_wit_8 : Prop :=
  (
forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : ((Z.rem i (Znth (j - 1) prime_l (0 : Int))) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) (PreH17 : (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot))) ,
  (intArray.seg prime 1 (n + 1) prime_l)
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  EX flag_l_2 : (List Int), EX prime_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= tot) ” &&
  “ (tot <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= tot) ” &&
  “ (2 <= (Znth (j - 1) prime_l_2 (0 : Int))) ” &&
  “ ((Znth (j - 1) prime_l_2 (0 : Int)) <= i) ” &&
  “ (EulerOuterState n (i + 1) tot flag_l_2 prime_l_2) ” &&
  “ (((@Zlength Int) (flag_l_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l_2)) = n) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= tot) ” &&
  “ (tot < (i + 1)) ”
  &&  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l_2)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l_2)
) ∨
(
forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : ((Z.rem i (Znth (j - 1) prime_l (0 : Int))) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) (PreH17 : (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot))) ,
  TT && emp 
|--
  “ (EulerOuterState n (i + 1) tot flag_l prime_l) ”
  &&  emp
)

noncomputable def get_prime_entail_wit_8_split_goal_1 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : ((Z.rem i (Znth (j - 1) prime_l (0 : Int))) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) (PreH17 : (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot))) ,
  (EulerOuterState n (i + 1) tot flag_l prime_l)

noncomputable def get_prime_entail_wit_9 : Prop :=
  (
forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : ((Z.rem i (Znth (j - 1) prime_l (0 : Int))) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) (PreH17 : (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot))) ,
  (intArray.seg prime 1 (n + 1) prime_l)
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  EX flag_l_2 : (List Int), EX prime_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= tot) ” &&
  “ (tot <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= tot) ” &&
  “ (EulerInnerState n i (j + 1) tot flag_l_2 prime_l_2) ” &&
  “ (2 <= (Znth j prime_l_2 (0 : Int))) ” &&
  “ ((Znth j prime_l_2 (0 : Int)) <= i) ” &&
  “ (((@Zlength Int) (flag_l_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l_2)) = n) ” &&
  “ (tot < (i + 1)) ”
  &&  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l_2)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l_2)
) ∨
(
forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : ((Z.rem i (Znth (j - 1) prime_l (0 : Int))) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) (PreH17 : (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot))) ,
  TT && emp 
|--
  “ ((Znth j prime_l (0 : Int)) <= i) ” &&
  “ (2 <= (Znth j prime_l (0 : Int))) ” &&
  “ (EulerInnerState n i (j + 1) tot flag_l prime_l) ” &&
  “ ((j + 1) <= tot) ”
  &&  emp
)

noncomputable def get_prime_entail_wit_9_split_goal_1 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : ((Z.rem i (Znth (j - 1) prime_l (0 : Int))) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) (PreH17 : (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot))) ,
  ((Znth j prime_l (0 : Int)) <= i)

noncomputable def get_prime_entail_wit_9_split_goal_2 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : ((Z.rem i (Znth (j - 1) prime_l (0 : Int))) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) (PreH17 : (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot))) ,
  (2 <= (Znth j prime_l (0 : Int)))

noncomputable def get_prime_entail_wit_9_split_goal_3 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : ((Z.rem i (Znth (j - 1) prime_l (0 : Int))) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) (PreH17 : (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot))) ,
  (EulerInnerState n i (j + 1) tot flag_l prime_l)

noncomputable def get_prime_entail_wit_9_split_goal_4 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : ((Z.rem i (Znth (j - 1) prime_l (0 : Int))) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH11 : (EulerInnerMarkedState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) (PreH17 : (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot))) ,
  ((j + 1) <= tot)

noncomputable def get_prime_entail_wit_10 : Prop :=
  (
forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= (j + 1))) (PreH8 : ((j + 1) <= tot)) (PreH9 : (EulerInnerState n i (j + 1) tot flag_l prime_l)) (PreH10 : (2 <= (Znth j prime_l (0 : Int)))) (PreH11 : ((Znth j prime_l (0 : Int)) <= i)) (PreH12 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH13 : (((@Zlength Int) (prime_l)) = n)) (PreH14 : (tot < (i + 1))) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  EX flag_l_2 : (List Int), EX prime_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= tot) ” &&
  “ (tot <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= tot) ” &&
  “ (EulerInnerState n i (j + 1) tot flag_l_2 prime_l_2) ” &&
  “ (2 <= (Znth ((j + 1) - 1) prime_l_2 (0 : Int))) ” &&
  “ ((Znth ((j + 1) - 1) prime_l_2 (0 : Int)) <= i) ” &&
  “ (((@Zlength Int) (flag_l_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l_2)) = n) ” &&
  “ (tot < (i + 1)) ”
  &&  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l_2)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l_2)
) ∨
(
forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= (j + 1))) (PreH8 : ((j + 1) <= tot)) (PreH9 : (EulerInnerState n i (j + 1) tot flag_l prime_l)) (PreH10 : (2 <= (Znth j prime_l (0 : Int)))) (PreH11 : ((Znth j prime_l (0 : Int)) <= i)) (PreH12 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH13 : (((@Zlength Int) (prime_l)) = n)) (PreH14 : (tot < (i + 1))) ,
  TT && emp 
|--
  “ ((Znth ((j + 1) - 1) prime_l (0 : Int)) <= i) ” &&
  “ (2 <= (Znth ((j + 1) - 1) prime_l (0 : Int))) ”
  &&  emp
)

noncomputable def get_prime_entail_wit_10_split_goal_1 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= (j + 1))) (PreH8 : ((j + 1) <= tot)) (PreH9 : (EulerInnerState n i (j + 1) tot flag_l prime_l)) (PreH10 : (2 <= (Znth j prime_l (0 : Int)))) (PreH11 : ((Znth j prime_l (0 : Int)) <= i)) (PreH12 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH13 : (((@Zlength Int) (prime_l)) = n)) (PreH14 : (tot < (i + 1))) ,
  ((Znth ((j + 1) - 1) prime_l (0 : Int)) <= i)

noncomputable def get_prime_entail_wit_10_split_goal_2 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= (j + 1))) (PreH8 : ((j + 1) <= tot)) (PreH9 : (EulerInnerState n i (j + 1) tot flag_l prime_l)) (PreH10 : (2 <= (Znth j prime_l (0 : Int)))) (PreH11 : ((Znth j prime_l (0 : Int)) <= i)) (PreH12 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH13 : (((@Zlength Int) (prime_l)) = n)) (PreH14 : (tot < (i + 1))) ,
  (2 <= (Znth ((j + 1) - 1) prime_l (0 : Int)))

noncomputable def get_prime_entail_wit_11_1 : Prop :=
  (
forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : ((i * (Znth (j - 1) prime_l (0 : Int))) > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : (EulerInnerState n i j tot flag_l prime_l)) (PreH11 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH12 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH13 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH14 : (((@Zlength Int) (prime_l)) = n)) (PreH15 : (tot < (i + 1))) ,
  (intArray.seg prime 1 (n + 1) prime_l)
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  EX flag_l_2 : (List Int), EX prime_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= tot) ” &&
  “ (tot < (i + 1)) ” &&
  “ (EulerOuterState n (i + 1) tot flag_l_2 prime_l_2) ” &&
  “ (((@Zlength Int) (flag_l_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l_2)) = n) ”
  &&  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l_2)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l_2)
) ∨
(
forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : ((i * (Znth (j - 1) prime_l (0 : Int))) > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : (EulerInnerState n i j tot flag_l prime_l)) (PreH11 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH12 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH13 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH14 : (((@Zlength Int) (prime_l)) = n)) (PreH15 : (tot < (i + 1))) ,
  TT && emp 
|--
  “ (EulerOuterState n (i + 1) tot flag_l prime_l) ”
  &&  emp
)

noncomputable def get_prime_entail_wit_11_1_split_goal_1 : Prop :=
  forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : ((i * (Znth (j - 1) prime_l (0 : Int))) > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= tot)) (PreH7 : (tot <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= tot)) (PreH10 : (EulerInnerState n i j tot flag_l prime_l)) (PreH11 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH12 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH13 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH14 : (((@Zlength Int) (prime_l)) = n)) (PreH15 : (tot < (i + 1))) ,
  (EulerOuterState n (i + 1) tot flag_l prime_l)

noncomputable def get_prime_entail_wit_11_2 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH10 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH11 : (EulerOuterState n (i + 1) tot flag_l prime_l)) (PreH12 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH13 : (((@Zlength Int) (prime_l)) = n)) (PreH14 : (2 <= (i + 1))) (PreH15 : ((i + 1) <= (n + 1))) (PreH16 : ((0 : Int) <= tot)) (PreH17 : (tot < (i + 1))) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  EX flag_l_2 : (List Int), EX prime_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= tot) ” &&
  “ (tot < (i + 1)) ” &&
  “ (EulerOuterState n (i + 1) tot flag_l_2 prime_l_2) ” &&
  “ (((@Zlength Int) (flag_l_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l_2)) = n) ”
  &&  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l_2)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l_2)

noncomputable def get_prime_entail_wit_12 : Prop :=
  (
forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= tot)) (PreH7 : (tot < i)) (PreH8 : (EulerOuterState n i tot flag_l prime_l)) (PreH9 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH10 : (((@Zlength Int) (prime_l)) = n)) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  EX flag_out : (List Int), EX prime_out : (List Int),
  “ ((0 : Int) <= tot) ” &&
  “ (tot <= n) ” &&
  “ (EulerSieveResult n tot flag_out prime_out) ”
  &&  (intArray.seg prime 1 (n + 1) prime_out)
  ** (intArray.undef_full ( &( "flag" ) ) 46341)
) ∨
(
forall (n : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= tot)) (PreH7 : (tot < i)) (PreH8 : (EulerOuterState n i tot flag_l prime_l)) (PreH9 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH10 : (((@Zlength Int) (prime_l)) = n)) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  EX flag_out : (List Int),
  “ ((0 : Int) <= tot) ” &&
  “ (tot <= n) ” &&
  “ (EulerSieveResult n tot flag_out prime_l) ”
  &&  (intArray.undef_full ( &( "flag" ) ) 46341)
)

noncomputable def get_prime_return_wit_1 : Prop :=
  (
forall (n : Int) (prime : Int) (flag_out : (List Int)) (prime_out : (List Int)) (tot : Int) ,
forall (PreH1 : ((0 : Int) <= tot)) (PreH2 : (tot <= n)) (PreH3 : (EulerSieveResult n tot flag_out prime_out)) ,
  (intArray.seg prime 1 (n + 1) prime_out)
|--
  EX prime_out_2 : (List Int), EX final_tot : Int,
  “ (prime = prime) ” &&
  “ ((0 : Int) <= final_tot) ” &&
  “ (final_tot <= n) ” &&
  “ (Modern.PrimePrefixList n final_tot prime_out_2) ”
  &&  (intArray.seg prime 1 (n + 1) prime_out_2)
) ∨
(
forall (n : Int) (flag_out : (List Int)) (prime_out : (List Int)) (tot : Int) ,
forall (PreH1 : ((0 : Int) <= tot)) (PreH2 : (tot <= n)) (PreH3 : (EulerSieveResult n tot flag_out prime_out)) ,
  TT && emp 
|--
  EX final_tot : Int,
  “ ((0 : Int) <= final_tot) ” &&
  “ (final_tot <= n) ” &&
  “ (Modern.PrimePrefixList n final_tot prime_out) ”
  &&  emp
)

noncomputable def get_prime_partial_solve_wit_1 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (prime : Int) (flag_init : (List Int)) (z : Int) ,
forall (PreH1 : (z <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (((@Zlength Int) (prime0)) = n)) (PreH5 : (2 <= z)) (PreH6 : (z <= (n + 1))) (PreH7 : (((@Zlength Int) (flag_init)) = (z - 2))) ,
  (intArray.seg prime 1 (n + 1) prime0)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.seg ( &( "flag" ) ) 2 z flag_init)
  ** (intArray.undef_seg ( &( "flag" ) ) z (n + 1))
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ (z <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (((@Zlength Int) (prime0)) = n) ” &&
  “ (2 <= z) ” &&
  “ (z <= (n + 1)) ” &&
  “ (((@Zlength Int) (flag_init)) = (z - 2)) ”
  &&  (((( &( "flag" ) ) + (z * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "flag" ) ) (z + 1) (n + 1))
  ** (intArray.seg prime 1 (n + 1) prime0)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.seg ( &( "flag" ) ) 2 z flag_init)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)

noncomputable def get_prime_partial_solve_wit_2 : Prop :=
  forall (prime0 : (List Int)) (n : Int) (prime : Int) (flag_l : (List Int)) (tot : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (tot = (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (EulerInitPrefix n i flag_l)) (PreH8 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH9 : (((@Zlength Int) (prime0)) = n)) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime0)
|--
  “ (i <= n) ” &&
  “ (tot = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (EulerInitPrefix n i flag_l) ” &&
  “ (((@Zlength Int) (flag_l)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime0)) = n) ”
  &&  (((( &( "flag" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "flag" ) ) i 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime0)

noncomputable def get_prime_partial_solve_wit_3 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= tot)) (PreH7 : (tot < i)) (PreH8 : (EulerOuterState n i tot flag_l prime_l)) (PreH9 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH10 : (((@Zlength Int) (prime_l)) = n)) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  “ (i <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ ((0 : Int) <= tot) ” &&
  “ (tot < i) ” &&
  “ (EulerOuterState n i tot flag_l prime_l) ” &&
  “ (((@Zlength Int) (flag_l)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l)) = n) ”
  &&  (((( &( "flag" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth (i - 2) flag_l (0 : Int))))
  ** (intArray.missing_i ( &( "flag" ) ) i 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)

noncomputable def get_prime_partial_solve_wit_4 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) ,
forall (PreH1 : ((Znth (i - 2) flag_l (0 : Int)) = i)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : ((0 : Int) <= tot)) (PreH8 : (tot < i)) (PreH9 : (EulerOuterState n i tot flag_l prime_l)) (PreH10 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH11 : (((@Zlength Int) (prime_l)) = n)) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  “ ((Znth (i - 2) flag_l (0 : Int)) = i) ” &&
  “ (i <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ ((0 : Int) <= tot) ” &&
  “ (tot < i) ” &&
  “ (EulerOuterState n i tot flag_l prime_l) ” &&
  “ (((@Zlength Int) (flag_l)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l)) = n) ”
  &&  (((prime + ((tot + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i prime (tot + 1) 1 (n + 1) prime_l)
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)

noncomputable def get_prime_partial_solve_wit_5 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : (EulerInnerState n i j tot flag_l prime_l)) (PreH10 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH11 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH12 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH13 : (((@Zlength Int) (prime_l)) = n)) (PreH14 : (tot < (i + 1))) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= tot) ” &&
  “ (tot <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= tot) ” &&
  “ (EulerInnerState n i j tot flag_l prime_l) ” &&
  “ (2 <= (Znth (j - 1) prime_l (0 : Int))) ” &&
  “ ((Znth (j - 1) prime_l (0 : Int)) <= i) ” &&
  “ (((@Zlength Int) (flag_l)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l)) = n) ” &&
  “ (tot < (i + 1)) ”
  &&  (((prime + (j * sizeof(INT)))) # Int |-> ((Znth (j - 1) prime_l (0 : Int))))
  ** (intArray.missing_i prime j 1 (n + 1) prime_l)
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)

noncomputable def get_prime_partial_solve_wit_6 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) ,
  (intArray.seg prime 1 (n + 1) prime_l)
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ (j <= tot) ” &&
  “ ((i * (Znth (j - 1) prime_l (0 : Int))) <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= tot) ” &&
  “ (tot <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= tot) ” &&
  “ (EulerInnerState n i j tot flag_l prime_l) ” &&
  “ (2 <= (Znth (j - 1) prime_l (0 : Int))) ” &&
  “ ((Znth (j - 1) prime_l (0 : Int)) <= i) ” &&
  “ (((@Zlength Int) (flag_l)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l)) = n) ” &&
  “ (tot < (i + 1)) ”
  &&  (((prime + (j * sizeof(INT)))) # Int |-> ((Znth (j - 1) prime_l (0 : Int))))
  ** (intArray.missing_i prime j 1 (n + 1) prime_l)
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)

noncomputable def get_prime_partial_solve_wit_7 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) ,
  (intArray.seg prime 1 (n + 1) prime_l)
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ (j <= tot) ” &&
  “ ((i * (Znth (j - 1) prime_l (0 : Int))) <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= tot) ” &&
  “ (tot <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= tot) ” &&
  “ (EulerInnerState n i j tot flag_l prime_l) ” &&
  “ (2 <= (Znth (j - 1) prime_l (0 : Int))) ” &&
  “ ((Znth (j - 1) prime_l (0 : Int)) <= i) ” &&
  “ (((@Zlength Int) (flag_l)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l)) = n) ” &&
  “ (tot < (i + 1)) ”
  &&  (((prime + (j * sizeof(INT)))) # Int |-> ((Znth (j - 1) prime_l (0 : Int))))
  ** (intArray.missing_i prime j 1 (n + 1) prime_l)
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)

noncomputable def get_prime_partial_solve_wit_8 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (j <= tot)) (PreH2 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= tot)) (PreH8 : (tot <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= tot)) (PreH11 : (EulerInnerState n i j tot flag_l prime_l)) (PreH12 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH13 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH14 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH15 : (((@Zlength Int) (prime_l)) = n)) (PreH16 : (tot < (i + 1))) ,
  (intArray.seg prime 1 (n + 1) prime_l)
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
|--
  “ (j <= tot) ” &&
  “ ((i * (Znth (j - 1) prime_l (0 : Int))) <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= tot) ” &&
  “ (tot <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= tot) ” &&
  “ (EulerInnerState n i j tot flag_l prime_l) ” &&
  “ (2 <= (Znth (j - 1) prime_l (0 : Int))) ” &&
  “ ((Znth (j - 1) prime_l (0 : Int)) <= i) ” &&
  “ (((@Zlength Int) (flag_l)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l)) = n) ” &&
  “ (tot < (i + 1)) ”
  &&  (((( &( "flag" ) ) + ((i * (Znth (j - 1) prime_l (0 : Int))) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "flag" ) ) (i * (Znth (j - 1) prime_l (0 : Int))) 2 (n + 1) flag_l)
  ** (intArray.seg prime 1 (n + 1) prime_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)

noncomputable def get_prime_partial_solve_wit_9 : Prop :=
  forall (n : Int) (prime : Int) (flag_l : (List Int)) (prime_l : (List Int)) (i : Int) (tot : Int) (j : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 46340)) (PreH3 : (2 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= tot)) (PreH6 : (tot <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= tot)) (PreH9 : ((i * (Znth (j - 1) prime_l (0 : Int))) <= n)) (PreH10 : (EulerInnerMarkedState n i j tot flag_l prime_l)) (PreH11 : (2 <= (Znth (j - 1) prime_l (0 : Int)))) (PreH12 : ((Znth (j - 1) prime_l (0 : Int)) <= i)) (PreH13 : (((@Zlength Int) (flag_l)) = (n - 1))) (PreH14 : (((@Zlength Int) (prime_l)) = n)) (PreH15 : (tot < (i + 1))) (PreH16 : (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot))) ,
  (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)
  ** (intArray.seg prime 1 (n + 1) prime_l)
|--
  “ (2 <= n) ” &&
  “ (n <= 46340) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= tot) ” &&
  “ (tot <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= tot) ” &&
  “ ((i * (Znth (j - 1) prime_l (0 : Int))) <= n) ” &&
  “ (EulerInnerMarkedState n i j tot flag_l prime_l) ” &&
  “ (2 <= (Znth (j - 1) prime_l (0 : Int))) ” &&
  “ ((Znth (j - 1) prime_l (0 : Int)) <= i) ” &&
  “ (((@Zlength Int) (flag_l)) = (n - 1)) ” &&
  “ (((@Zlength Int) (prime_l)) = n) ” &&
  “ (tot < (i + 1)) ” &&
  “ (¬((Z.divide (Znth (j - 1) prime_l (0 : Int)) i)) -> ((j + 1) <= tot)) ”
  &&  (((prime + (j * sizeof(INT)))) # Int |-> ((Znth (j - 1) prime_l (0 : Int))))
  ** (intArray.missing_i prime j 1 (n + 1) prime_l)
  ** (intArray.seg ( &( "flag" ) ) 2 (n + 1) flag_l)
  ** (intArray.undef_seg ( &( "flag" ) ) (0 : Int) 2)
  ** (intArray.undef_seg ( &( "flag" ) ) (n + 1) 46341)


structure VC_Correct : Type where
  proof_of_get_prime_safety_wit_1 : get_prime_safety_wit_1
  proof_of_get_prime_safety_wit_2 : get_prime_safety_wit_2
  proof_of_get_prime_safety_wit_3 : get_prime_safety_wit_3
  proof_of_get_prime_safety_wit_4 : get_prime_safety_wit_4
  proof_of_get_prime_safety_wit_5 : get_prime_safety_wit_5
  proof_of_get_prime_safety_wit_6 : get_prime_safety_wit_6
  proof_of_get_prime_safety_wit_7 : get_prime_safety_wit_7
  proof_of_get_prime_safety_wit_8 : get_prime_safety_wit_8
  proof_of_get_prime_safety_wit_9 : get_prime_safety_wit_9
  proof_of_get_prime_safety_wit_10 : get_prime_safety_wit_10
  proof_of_get_prime_safety_wit_11 : get_prime_safety_wit_11
  proof_of_get_prime_safety_wit_12 : get_prime_safety_wit_12
  proof_of_get_prime_safety_wit_13 : get_prime_safety_wit_13
  proof_of_get_prime_safety_wit_14 : get_prime_safety_wit_14
  proof_of_get_prime_safety_wit_15 : get_prime_safety_wit_15
  proof_of_get_prime_safety_wit_16 : get_prime_safety_wit_16
  proof_of_get_prime_safety_wit_17 : get_prime_safety_wit_17
  proof_of_get_prime_safety_wit_18 : get_prime_safety_wit_18
  proof_of_get_prime_safety_wit_19 : get_prime_safety_wit_19
  proof_of_get_prime_safety_wit_20 : get_prime_safety_wit_20
  proof_of_get_prime_safety_wit_21 : get_prime_safety_wit_21
  proof_of_get_prime_safety_wit_22 : get_prime_safety_wit_22
  proof_of_get_prime_safety_wit_23 : get_prime_safety_wit_23
  proof_of_get_prime_safety_wit_24 : get_prime_safety_wit_24
  proof_of_get_prime_entail_wit_11_2 : get_prime_entail_wit_11_2
  proof_of_get_prime_partial_solve_wit_1 : get_prime_partial_solve_wit_1
  proof_of_get_prime_partial_solve_wit_2 : get_prime_partial_solve_wit_2
  proof_of_get_prime_partial_solve_wit_3 : get_prime_partial_solve_wit_3
  proof_of_get_prime_partial_solve_wit_4 : get_prime_partial_solve_wit_4
  proof_of_get_prime_partial_solve_wit_5 : get_prime_partial_solve_wit_5
  proof_of_get_prime_partial_solve_wit_6 : get_prime_partial_solve_wit_6
  proof_of_get_prime_partial_solve_wit_7 : get_prime_partial_solve_wit_7
  proof_of_get_prime_partial_solve_wit_8 : get_prime_partial_solve_wit_8
  proof_of_get_prime_partial_solve_wit_9 : get_prime_partial_solve_wit_9
  proof_of_get_prime_entail_wit_1 : get_prime_entail_wit_1
  proof_of_get_prime_entail_wit_2 : get_prime_entail_wit_2
  proof_of_get_prime_entail_wit_3 : get_prime_entail_wit_3
  proof_of_get_prime_entail_wit_4 : get_prime_entail_wit_4
  proof_of_get_prime_entail_wit_5 : get_prime_entail_wit_5
  proof_of_get_prime_entail_wit_6_1 : get_prime_entail_wit_6_1
  proof_of_get_prime_entail_wit_6_2 : get_prime_entail_wit_6_2
  proof_of_get_prime_entail_wit_7 : get_prime_entail_wit_7
  proof_of_get_prime_entail_wit_8 : get_prime_entail_wit_8
  proof_of_get_prime_entail_wit_9 : get_prime_entail_wit_9
  proof_of_get_prime_entail_wit_10 : get_prime_entail_wit_10
  proof_of_get_prime_entail_wit_11_1 : get_prime_entail_wit_11_1
  proof_of_get_prime_entail_wit_12 : get_prime_entail_wit_12
  proof_of_get_prime_return_wit_1 : get_prime_return_wit_1

end SimpleC.EE.LLM_bench.Algorithms.sieve_of_euler.sieve_of_euler_goal
