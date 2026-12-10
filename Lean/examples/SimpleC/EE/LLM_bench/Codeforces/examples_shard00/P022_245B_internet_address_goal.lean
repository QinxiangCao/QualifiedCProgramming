import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib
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

noncomputable def solver_safety_wit_1 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "ru" ) )) # Int |-> ((-1)))
  ** ((( &( "p" ) )) # Int |-> (4))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "ru" ) )) # Int |-> ((-1)))
  ** ((( &( "p" ) )) # Int |-> (3))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "ru" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |-> (4))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "ru" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |-> (4))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "ru" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |-> (3))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "ru" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |-> (3))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH2 : (1 <= ((@Zlength Int) (plain)))) (PreH3 : (((@Zlength Int) (plain)) <= 50)) (PreH4 : (Pre plain)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "p" ) )) # Int |->_)
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH2 : (1 <= ((@Zlength Int) (plain)))) (PreH3 : (((@Zlength Int) (plain)) <= 50)) (PreH4 : (Pre plain)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "p" ) )) # Int |->_)
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (104 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 104) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "p" ) )) # Int |->_)
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "p" ) )) # Int |->_)
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ru" ) )) # Int |-> ((-1)))
  ** ((( &( "p" ) )) # Int |-> (4))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ ((4 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (4 + 1)) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ru" ) )) # Int |-> ((-1)))
  ** ((( &( "p" ) )) # Int |-> (4))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ru" ) )) # Int |-> ((-1)))
  ** ((( &( "p" ) )) # Int |-> (3))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ ((3 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (3 + 1)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "ru" ) )) # Int |-> ((-1)))
  ** ((( &( "p" ) )) # Int |-> (3))
  ** ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** ((( &( "n" ) )) # Int |-> (retval))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= i)) (PreH8 : (i <= marker)) (PreH9 : ((marker + 1) < n)) (PreH10 : ((Znth marker plain (0 : Int)) = 114)) (PreH11 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH12 : (ru = (-1))) (PreH13 : (k = (0 : Int))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= i)) (PreH8 : (i <= marker)) (PreH9 : ((marker + 1) < n)) (PreH10 : ((Znth marker plain (0 : Int)) = 114)) (PreH11 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH12 : (ru = (-1))) (PreH13 : (k = (0 : Int))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= i)) (PreH8 : (i <= marker)) (PreH9 : ((marker + 1) < n)) (PreH10 : ((Znth marker plain (0 : Int)) = 114)) (PreH11 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH12 : (ru = (-1))) (PreH13 : (k = (0 : Int))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= i)) (PreH8 : (i <= marker)) (PreH9 : ((marker + 1) < n)) (PreH10 : ((Znth marker plain (0 : Int)) = 114)) (PreH11 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH12 : (ru = (-1))) (PreH13 : (k = (0 : Int))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1) < n)) (PreH11 : ((Znth marker plain (0 : Int)) = 114)) (PreH12 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = (0 : Int))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ False ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1) < n)) (PreH11 : ((Znth marker plain (0 : Int)) = 114)) (PreH12 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = (0 : Int))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ False ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1) < n)) (PreH11 : ((Znth marker plain (0 : Int)) = 114)) (PreH12 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (114 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 114) ”

noncomputable def solver_safety_wit_22 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1) < n)) (PreH11 : ((Znth marker plain (0 : Int)) = 114)) (PreH12 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (114 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 114) ”

noncomputable def solver_safety_wit_23 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_24 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_25 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (117 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 117) ”

noncomputable def solver_safety_wit_28 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (117 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 117) ”

noncomputable def solver_safety_wit_29 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_30 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_31 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_32 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_34 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_36 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_38 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_39 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_40 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_41 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_42 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_43 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_44 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_45 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_46 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_47 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (58 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 58) ”

noncomputable def solver_safety_wit_48 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (58 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 58) ”

noncomputable def solver_safety_wit_49 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_50 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_51 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_52 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_53 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (47 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 47) ”

noncomputable def solver_safety_wit_54 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (47 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 47) ”

noncomputable def solver_safety_wit_55 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (((k + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((k + 1) + 1)) ”

noncomputable def solver_safety_wit_56 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_57 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (((k + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((k + 1) + 1)) ”

noncomputable def solver_safety_wit_58 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_59 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (47 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 47) ”

noncomputable def solver_safety_wit_60 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (47 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 47) ”

noncomputable def solver_safety_wit_61 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((((k + 1) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((k + 1) + 1) + 1)) ”

noncomputable def solver_safety_wit_62 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_63 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((((k + 1) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((k + 1) + 1) + 1)) ”

noncomputable def solver_safety_wit_64 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_65 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_66 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_67 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_68 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_69 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_70 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_71 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_72 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_73 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (46 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 46) ”

noncomputable def solver_safety_wit_74 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (46 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 46) ”

noncomputable def solver_safety_wit_75 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_76 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_77 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_78 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_79 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (114 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 114) ”

noncomputable def solver_safety_wit_80 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (114 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 114) ”

noncomputable def solver_safety_wit_81 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (((k + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((k + 1) + 1)) ”

noncomputable def solver_safety_wit_82 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_83 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (((k + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((k + 1) + 1)) ”

noncomputable def solver_safety_wit_84 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_85 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (117 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 117) ”

noncomputable def solver_safety_wit_86 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (117 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 117) ”

noncomputable def solver_safety_wit_87 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) ((((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((((k + 1) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((k + 1) + 1) + 1)) ”

noncomputable def solver_safety_wit_88 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) ((((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_89 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) ((((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((((k + 1) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((k + 1) + 1) + 1)) ”

noncomputable def solver_safety_wit_90 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) ((((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (((k + 1) + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_91 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (ru + 6))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ ((ru + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ru + 2)) ”

noncomputable def solver_safety_wit_92 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (ru + 6))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ ((ru + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ru + 2)) ”

noncomputable def solver_safety_wit_93 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (ru + 6))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_94 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (ru + 6))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_95 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (47 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 47) ”

noncomputable def solver_safety_wit_96 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (47 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 47) ”

noncomputable def solver_safety_wit_97 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_98 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_99 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_100 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_101 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((ru + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ru + 2)) ”

noncomputable def solver_safety_wit_102 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_103 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((ru + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ru + 2)) ”

noncomputable def solver_safety_wit_104 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_105 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_106 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_107 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_108 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_109 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_110 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_111 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_112 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_113 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_114 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ru" ) )) # Int |-> (ru))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (plain)))) -> ((97 <= (Znth i plain (0 : Int))) ∧ ((Znth i plain (0 : Int)) <= 122)))) (PreH4 : (Pre plain)) ,
  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ (1 <= ((@Zlength Int) (plain))) ” &&
  “ (((@Zlength Int) (plain)) <= 50) ” &&
  “ (Pre plain) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  plain) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (plain)))) -> ((97 <= (Znth i plain (0 : Int))) ∧ ((Znth i plain (0 : Int)) <= 122)))) (PreH4 : (Pre plain)) ,
  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain))) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  plain) ”
  &&  (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (plain)) + 1) ( SimpleC.stdlib.string_lib.c_string  (plain)))
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (plain : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (plain)))) -> ((97 <= (Znth i plain (0 : Int))) ∧ ((Znth i plain (0 : Int)) <= 122)))) (PreH4 : (Pre plain)) ,
  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX) ”

noncomputable def solver_entail_wit_1_split_goal_2 : Prop :=
  forall (plain : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (plain)))) -> ((97 <= (Znth i plain (0 : Int))) ∧ ((Znth i plain (0 : Int)) <= 122)))) (PreH4 : (Pre plain)) ,
  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain))) ”

noncomputable def solver_entail_wit_1_split_goal_3 : Prop :=
  forall (plain : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (plain)))) -> ((97 <= (Znth i plain (0 : Int))) ∧ ((Znth i plain (0 : Int)) <= 122)))) (PreH4 : (Pre plain)) ,
  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  plain) ”

noncomputable def solver_entail_wit_1_split_goal_spatial : Prop :=
  forall (plain : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (plain)))) -> ((97 <= (Znth i plain (0 : Int))) ∧ ((Znth i plain (0 : Int)) <= 122)))) (PreH4 : (Pre plain)) ,
  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (plain)) + 1) ( SimpleC.stdlib.string_lib.c_string  (plain)))

noncomputable def solver_entail_wit_2_1 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** (charArray.undef_full out 72)
|--
  EX marker : Int,
  “ (retval = ((@Zlength Int) (plain))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 50) ” &&
  “ (Pre plain) ” &&
  “ (4 = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (4) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((4 + 1) <= (4 + 1)) ” &&
  “ ((4 + 1) <= marker) ” &&
  “ ((marker + 1) < retval) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ” &&
  “ ((-1) = (-1)) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (charArray.full s (retval + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (s : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (plain)) + 1) ( SimpleC.stdlib.string_lib.c_string  (plain)))
|--
  EX marker : Int,
  “ (retval = ((@Zlength Int) (plain))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 50) ” &&
  “ (Pre plain) ” &&
  “ (((@sublist Int) ((0 : Int)) (4) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((4 + 1) <= (4 + 1)) ” &&
  “ ((4 + 1) <= marker) ” &&
  “ ((marker + 1) < retval) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ”
  &&  (charArray.full s (retval + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
)

noncomputable def solver_entail_wit_2_2 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** (charArray.undef_full out 72)
|--
  EX marker : Int,
  “ (retval = ((@Zlength Int) (plain))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 50) ” &&
  “ (Pre plain) ” &&
  “ (3 = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (3) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((3 + 1) <= (3 + 1)) ” &&
  “ ((3 + 1) <= marker) ” &&
  “ ((marker + 1) < retval) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ” &&
  “ ((-1) = (-1)) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (charArray.full s (retval + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (s : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (plain)) + 1) ( SimpleC.stdlib.string_lib.c_string  (plain)))
|--
  EX marker : Int,
  “ (retval = ((@Zlength Int) (plain))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 50) ” &&
  “ (Pre plain) ” &&
  “ (((@sublist Int) ((0 : Int)) (3) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((3 + 1) <= (3 + 1)) ” &&
  “ ((3 + 1) <= marker) ” &&
  “ ((marker + 1) < retval) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ”
  &&  (charArray.full s (retval + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
)

noncomputable def solver_entail_wit_3_1 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ ((Znth i plain (0 : Int)) = 114) ” &&
  “ ((Znth (i + 1) plain (0 : Int)) = 117) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  TT && emp 
|--
  “ ((Znth (i + 1) plain (0 : Int)) = 117) ” &&
  “ ((Znth i plain (0 : Int)) = 114) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_1_split_goal_1 : Prop :=
  forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  ((Znth (i + 1) plain (0 : Int)) = 117)

noncomputable def solver_entail_wit_3_1_split_goal_2 : Prop :=
  forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  ((Znth i plain (0 : Int)) = 114)

noncomputable def solver_entail_wit_3_2 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ ((Znth i plain (0 : Int)) = 114) ” &&
  “ ((Znth (i + 1) plain (0 : Int)) = 117) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  TT && emp 
|--
  “ ((Znth (i + 1) plain (0 : Int)) = 117) ” &&
  “ ((Znth i plain (0 : Int)) = 114) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_2_split_goal_1 : Prop :=
  forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  ((Znth (i + 1) plain (0 : Int)) = 117)

noncomputable def solver_entail_wit_3_2_split_goal_2 : Prop :=
  forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  ((Znth i plain (0 : Int)) = 114)

noncomputable def solver_entail_wit_4_1 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  EX marker_2 : Int,
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < n) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  TT && emp 
|--
  EX marker_2 : Int,
  “ ((4 + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < ((@Zlength Int) (plain))) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  EX marker_2 : Int,
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < n) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  TT && emp 
|--
  EX marker_2 : Int,
  “ ((3 + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < ((@Zlength Int) (plain))) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_3 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  EX marker_2 : Int,
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < n) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 3)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  TT && emp 
|--
  EX marker_2 : Int,
  “ ((3 + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < ((@Zlength Int) (plain))) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_4 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  EX marker_2 : Int,
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < n) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 117)) (PreH2 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength Int) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain)) (PreH8 : (p = 4)) (PreH9 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH10 : ((p + 1) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1) < n)) (PreH13 : ((Znth marker plain (0 : Int)) = 114)) (PreH14 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = (0 : Int))) ,
  TT && emp 
|--
  EX marker_2 : Int,
  “ ((4 + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= marker_2) ” &&
  “ ((marker_2 + 1) < ((@Zlength Int) (plain))) ” &&
  “ ((Znth marker_2 plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker_2 + 1) plain (0 : Int)) = 117) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (charArray.undef_full out 72)
|--
  (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (charArray.undef_seg out k 72)
)

noncomputable def solver_entail_wit_5_1_split_goal_spatial : Prop :=
  forall (plain : (List Int)) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (charArray.undef_full out 72)
|--
  (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_entail_wit_5_2 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (k = (0 : Int)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (charArray.undef_full out 72)
|--
  (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (charArray.undef_seg out k 72)
)

noncomputable def solver_entail_wit_5_2_split_goal_spatial : Prop :=
  forall (plain : (List Int)) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (charArray.undef_full out 72)
|--
  (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_entail_wit_6_1 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= p) ” &&
  “ ((k + 1) = (i + 1)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (plain)))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (plain))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_1_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (plain)))

noncomputable def solver_entail_wit_6_2 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= p) ” &&
  “ ((k + 1) = (i + 1)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (plain)))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (plain))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_2_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (plain)))

noncomputable def solver_entail_wit_7_1 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((((k + 1) + 1) + 1) = (p + 3)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  TT && emp 
|--
  “ ((((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_1_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  ((((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))))

noncomputable def solver_entail_wit_7_2 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((((k + 1) + 1) + 1) = (p + 3)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  TT && emp 
|--
  “ ((((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_2_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  ((((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))))

noncomputable def solver_entail_wit_8_1 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (p + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= p) ” &&
  “ (p <= ru) ” &&
  “ (k = (p + 3)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (p) (plain)))))
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (p + 3))) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (3) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) (3) (plain))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_1_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (p + 3))) ,
  ((((@sublist Int) ((0 : Int)) (3) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) (3) (plain)))))

noncomputable def solver_entail_wit_8_2 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (p + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= p) ” &&
  “ (p <= ru) ” &&
  “ (k = (p + 3)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (p) (plain)))))
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (p + 3))) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (4) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) (4) (plain))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_2_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (p + 3))) ,
  ((((@sublist Int) ((0 : Int)) (4) (plain)) ++ (58 :: (47 :: (47 :: (@List.nil Int))))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) (4) (plain)))))

noncomputable def solver_entail_wit_9_1 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= (i + 1)) ” &&
  “ ((i + 1) <= ru) ” &&
  “ ((k + 1) = ((i + 1) + 3)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) ((i + 1)) (plain)))))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  TT && emp 
|--
  “ (((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) ((i + 1)) (plain))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_1_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) ((i + 1)) (plain)))))

noncomputable def solver_entail_wit_9_2 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= (i + 1)) ” &&
  “ ((i + 1) <= ru) ” &&
  “ ((k + 1) = ((i + 1) + 3)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) ((i + 1)) (plain)))))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  TT && emp 
|--
  “ (((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) ((i + 1)) (plain))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_2_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) (i) (plain)))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) ((i + 1)) (plain)))))

noncomputable def solver_entail_wit_10_1 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) ((((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((((k + 1) + 1) + 1) = (ru + 6)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  TT && emp 
|--
  “ (((((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_1_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (((((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (3) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))

noncomputable def solver_entail_wit_10_2 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) ((((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((((k + 1) + 1) + 1) = (ru + 6)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (((k + 1) + 1) + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  TT && emp 
|--
  “ (((((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_2_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (((((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (4) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))) ++ (117 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))

noncomputable def solver_entail_wit_11_1 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= (ru + 2)) ” &&
  “ ((ru + 2) <= n) ” &&
  “ ((k + 1) = ((ru + 2) + 5)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((ru + 2)) (plain))))))))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  TT && emp 
|--
  “ (((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((ru + 2)) (plain)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_1_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((ru + 2)) (plain))))))))

noncomputable def solver_entail_wit_11_2 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= (ru + 2)) ” &&
  “ ((ru + 2) <= n) ” &&
  “ ((k + 1) = ((ru + 2) + 5)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((ru + 2)) (plain))))))))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  TT && emp 
|--
  “ (((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((ru + 2)) (plain)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_2_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))) ++ (47 :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((ru + 2)) (plain))))))))

noncomputable def solver_entail_wit_12_1 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((k + 1) = ((i + 1) + 5)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((i + 1)) (plain))))))))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  TT && emp 
|--
  “ (((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((i + 1)) (plain)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_1_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((i + 1)) (plain))))))))

noncomputable def solver_entail_wit_12_2 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((k + 1) = ((i + 1) + 5)) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((i + 1)) (plain))))))))
  ** (charArray.undef_seg out (k + 1) 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  TT && emp 
|--
  “ (((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((i + 1)) (plain)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_2_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))) ++ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) :: (@List.nil Int))) = (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) ((i + 1)) (plain))))))))

noncomputable def solver_entail_wit_13_1 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)
|--
  EX address : (List Int),
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address) ” &&
  “ (k = ((@Zlength Int) (address))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 72) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  TT && emp 
|--
  “ ((i + 5) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain)))))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_1_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  ((i + 5) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))))

noncomputable def solver_entail_wit_13_1_split_goal_2 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))

noncomputable def solver_entail_wit_13_2 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)
|--
  EX address : (List Int),
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address) ” &&
  “ (k = ((@Zlength Int) (address))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 72) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  TT && emp 
|--
  “ ((i + 5) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain)))))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_2_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  ((i + 5) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))))

noncomputable def solver_entail_wit_13_2_split_goal_2 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))

noncomputable def solver_entail_wit_13_3 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  EX address : (List Int),
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address) ” &&
  “ (k = ((@Zlength Int) (address))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 72) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  TT && emp 
|--
  “ ((ru + 6) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int)))))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_3_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((ru + 6) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))))

noncomputable def solver_entail_wit_13_3_split_goal_2 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (3) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (3) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))

noncomputable def solver_entail_wit_13_4 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  EX address : (List Int),
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address) ” &&
  “ (k = ((@Zlength Int) (address))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 72) ”
  &&  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  TT && emp 
|--
  “ ((ru + 6) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int)))))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int)))))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_4_split_goal_1 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ((ru + 6) = ((@Zlength Int) ((((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))))

noncomputable def solver_entail_wit_13_4_split_goal_2 : Prop :=
  forall (plain : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) >= n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain (((@sublist Int) ((0 : Int)) (4) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (4) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (charArray.seg out (0 : Int) (k + 1) (address ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX address_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address_2) ”
  &&  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (address_2)) + 1) (address_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (address_2)) + 1) 72)
) ∨
(
forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (charArray.seg out (0 : Int) (k + 1) (address ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX address_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address_2) ”
  &&  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (address_2)) + 1) (address_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (address_2)) + 1) 72)
)

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (charArray.seg out (0 : Int) (k + 1) (address ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX address_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address_2) ”
  &&  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (address_2)) + 1) (address_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (address_2)) + 1) 72)
) ∨
(
forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (charArray.seg out (0 : Int) (k + 1) (address ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX address_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address_2) ”
  &&  (charArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full out (((@Zlength Int) (address_2)) + 1) (address_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (address_2)) + 1) 72)
)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : (Pre plain)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** (charArray.undef_full out 72)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  plain) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX) ” &&
  “ (1 <= ((@Zlength Int) (plain))) ” &&
  “ (((@Zlength Int) (plain)) <= 50) ” &&
  “ (Pre plain) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  plain) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** (charArray.undef_full out 72)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1) < n)) (PreH11 : ((Znth marker plain (0 : Int)) = 114)) (PreH12 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= i) ” &&
  “ (i <= marker) ” &&
  “ ((marker + 1) < n) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1) < n)) (PreH11 : ((Znth marker plain (0 : Int)) = 114)) (PreH12 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= i) ” &&
  “ (i <= marker) ” &&
  “ ((marker + 1) < n) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 4)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= i) ” &&
  “ (i <= marker) ” &&
  “ ((marker + 1) < n) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (((s + ((i + 1) * sizeof(CHAR)))) # Char |-> ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (i + 1) (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (marker : Int) (n : Int) (p : Int) (i : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength Int) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain)) (PreH7 : (p = 3)) (PreH8 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH9 : ((p + 1) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1) < n)) (PreH12 : ((Znth marker plain (0 : Int)) = 114)) (PreH13 : ((Znth (marker + 1) plain (0 : Int)) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = (0 : Int))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)
|--
  “ ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 114) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= i) ” &&
  “ (i <= marker) ” &&
  “ ((marker + 1) < n) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ” &&
  “ (ru = (-1)) ” &&
  “ (k = (0 : Int)) ”
  &&  (((s + ((i + 1) * sizeof(CHAR)))) # Char |-> ((Znth (i + 1) (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (i + 1) (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_full out 72)

noncomputable def solver_partial_solve_wit_6 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_partial_solve_wit_7 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))

noncomputable def solver_partial_solve_wit_8 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_partial_solve_wit_9 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))

noncomputable def solver_partial_solve_wit_10 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (i >= p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))

noncomputable def solver_partial_solve_wit_11 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))
  ** (charArray.undef_seg out k 72)
|--
  “ (i >= p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) (i) (plain)))

noncomputable def solver_partial_solve_wit_12 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + ((k + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_13 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + ((k + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_14 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + (((k + 1) + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_15 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= p) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= p) ” &&
  “ (k = i) ”
  &&  (((out + (((k + 1) + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) ((k + 1) + 1) ((((@sublist Int) ((0 : Int)) (i) (plain)) ++ (58 :: (@List.nil Int))) ++ (47 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_16 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_partial_solve_wit_17 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))

noncomputable def solver_partial_solve_wit_18 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_partial_solve_wit_19 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))

noncomputable def solver_partial_solve_wit_20 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i >= ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))

noncomputable def solver_partial_solve_wit_21 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i >= ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))))

noncomputable def solver_partial_solve_wit_22 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + ((k + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_23 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + ((k + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) (k + 1) ((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_24 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + (((k + 1) + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_25 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3))) ,
  (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.undef_seg out ((k + 1) + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (i >= ru) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (p <= i) ” &&
  “ (i <= ru) ” &&
  “ (k = (i + 3)) ”
  &&  (((out + (((k + 1) + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (((k + 1) + 1) + 1) 72)
  ** (charArray.seg out (0 : Int) ((k + 1) + 1) (((((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ ((@sublist Int) (p) (i) (plain)))) ++ (46 :: (@List.nil Int))) ++ (114 :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_26 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ ((ru + 2) < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (k = (ru + 6)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))

noncomputable def solver_partial_solve_wit_27 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : ((ru + 2) < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 1) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : (k = (ru + 6))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ ((ru + 2) < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ (k = (ru + 6)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ (46 :: (114 :: (117 :: (@List.nil Int))))))))

noncomputable def solver_partial_solve_wit_28 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= i) ” &&
  “ (i <= n) ” &&
  “ (k = (i + 5)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_partial_solve_wit_29 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 3)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= i) ” &&
  “ (i <= n) ” &&
  “ (k = (i + 5)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))

noncomputable def solver_partial_solve_wit_30 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= i) ” &&
  “ (i <= n) ” &&
  “ (k = (i + 5)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (plain ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)

noncomputable def solver_partial_solve_wit_31 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (i : Int) (k : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain)) (PreH6 : (p = 4)) (PreH7 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH8 : ((p + 1) <= ru)) (PreH9 : ((ru + 2) < n)) (PreH10 : ((Znth ru plain (0 : Int)) = 114)) (PreH11 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH12 : ((ru + 2) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5))) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))
  ** (charArray.undef_seg out k 72)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 2) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((ru + 2) <= i) ” &&
  “ (i <= n) ” &&
  “ (k = (i + 5)) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k (((@sublist Int) ((0 : Int)) (p) (plain)) ++ ((58 :: (47 :: (47 :: (@List.nil Int)))) ++ (((@sublist Int) (p) (ru) (plain)) ++ ((46 :: (114 :: (117 :: (@List.nil Int)))) ++ ((47 :: (@List.nil Int)) ++ ((@sublist Int) ((ru + 2)) (i) (plain))))))))

noncomputable def solver_partial_solve_wit_32 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address) ” &&
  “ (k = ((@Zlength Int) (address))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 72) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)

noncomputable def solver_partial_solve_wit_33 : Prop :=
  forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)
  ** (charArray.undef_seg out k 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address) ” &&
  “ (k = ((@Zlength Int) (address))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 72) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg out (k + 1) 72)
  ** (charArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.seg out (0 : Int) k address)


structure VC_Correct : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1
  proof_of_solver_safety_wit_2 : solver_safety_wit_2
  proof_of_solver_safety_wit_3 : solver_safety_wit_3
  proof_of_solver_safety_wit_4 : solver_safety_wit_4
  proof_of_solver_safety_wit_5 : solver_safety_wit_5
  proof_of_solver_safety_wit_6 : solver_safety_wit_6
  proof_of_solver_safety_wit_7 : solver_safety_wit_7
  proof_of_solver_safety_wit_8 : solver_safety_wit_8
  proof_of_solver_safety_wit_9 : solver_safety_wit_9
  proof_of_solver_safety_wit_10 : solver_safety_wit_10
  proof_of_solver_safety_wit_11 : solver_safety_wit_11
  proof_of_solver_safety_wit_12 : solver_safety_wit_12
  proof_of_solver_safety_wit_13 : solver_safety_wit_13
  proof_of_solver_safety_wit_14 : solver_safety_wit_14
  proof_of_solver_safety_wit_15 : solver_safety_wit_15
  proof_of_solver_safety_wit_16 : solver_safety_wit_16
  proof_of_solver_safety_wit_17 : solver_safety_wit_17
  proof_of_solver_safety_wit_18 : solver_safety_wit_18
  proof_of_solver_safety_wit_19 : solver_safety_wit_19
  proof_of_solver_safety_wit_20 : solver_safety_wit_20
  proof_of_solver_safety_wit_21 : solver_safety_wit_21
  proof_of_solver_safety_wit_22 : solver_safety_wit_22
  proof_of_solver_safety_wit_23 : solver_safety_wit_23
  proof_of_solver_safety_wit_24 : solver_safety_wit_24
  proof_of_solver_safety_wit_25 : solver_safety_wit_25
  proof_of_solver_safety_wit_26 : solver_safety_wit_26
  proof_of_solver_safety_wit_27 : solver_safety_wit_27
  proof_of_solver_safety_wit_28 : solver_safety_wit_28
  proof_of_solver_safety_wit_29 : solver_safety_wit_29
  proof_of_solver_safety_wit_30 : solver_safety_wit_30
  proof_of_solver_safety_wit_31 : solver_safety_wit_31
  proof_of_solver_safety_wit_32 : solver_safety_wit_32
  proof_of_solver_safety_wit_33 : solver_safety_wit_33
  proof_of_solver_safety_wit_34 : solver_safety_wit_34
  proof_of_solver_safety_wit_35 : solver_safety_wit_35
  proof_of_solver_safety_wit_36 : solver_safety_wit_36
  proof_of_solver_safety_wit_37 : solver_safety_wit_37
  proof_of_solver_safety_wit_38 : solver_safety_wit_38
  proof_of_solver_safety_wit_39 : solver_safety_wit_39
  proof_of_solver_safety_wit_40 : solver_safety_wit_40
  proof_of_solver_safety_wit_41 : solver_safety_wit_41
  proof_of_solver_safety_wit_42 : solver_safety_wit_42
  proof_of_solver_safety_wit_43 : solver_safety_wit_43
  proof_of_solver_safety_wit_44 : solver_safety_wit_44
  proof_of_solver_safety_wit_45 : solver_safety_wit_45
  proof_of_solver_safety_wit_46 : solver_safety_wit_46
  proof_of_solver_safety_wit_47 : solver_safety_wit_47
  proof_of_solver_safety_wit_48 : solver_safety_wit_48
  proof_of_solver_safety_wit_49 : solver_safety_wit_49
  proof_of_solver_safety_wit_50 : solver_safety_wit_50
  proof_of_solver_safety_wit_51 : solver_safety_wit_51
  proof_of_solver_safety_wit_52 : solver_safety_wit_52
  proof_of_solver_safety_wit_53 : solver_safety_wit_53
  proof_of_solver_safety_wit_54 : solver_safety_wit_54
  proof_of_solver_safety_wit_55 : solver_safety_wit_55
  proof_of_solver_safety_wit_56 : solver_safety_wit_56
  proof_of_solver_safety_wit_57 : solver_safety_wit_57
  proof_of_solver_safety_wit_58 : solver_safety_wit_58
  proof_of_solver_safety_wit_59 : solver_safety_wit_59
  proof_of_solver_safety_wit_60 : solver_safety_wit_60
  proof_of_solver_safety_wit_61 : solver_safety_wit_61
  proof_of_solver_safety_wit_62 : solver_safety_wit_62
  proof_of_solver_safety_wit_63 : solver_safety_wit_63
  proof_of_solver_safety_wit_64 : solver_safety_wit_64
  proof_of_solver_safety_wit_65 : solver_safety_wit_65
  proof_of_solver_safety_wit_66 : solver_safety_wit_66
  proof_of_solver_safety_wit_67 : solver_safety_wit_67
  proof_of_solver_safety_wit_68 : solver_safety_wit_68
  proof_of_solver_safety_wit_69 : solver_safety_wit_69
  proof_of_solver_safety_wit_70 : solver_safety_wit_70
  proof_of_solver_safety_wit_71 : solver_safety_wit_71
  proof_of_solver_safety_wit_72 : solver_safety_wit_72
  proof_of_solver_safety_wit_73 : solver_safety_wit_73
  proof_of_solver_safety_wit_74 : solver_safety_wit_74
  proof_of_solver_safety_wit_75 : solver_safety_wit_75
  proof_of_solver_safety_wit_76 : solver_safety_wit_76
  proof_of_solver_safety_wit_77 : solver_safety_wit_77
  proof_of_solver_safety_wit_78 : solver_safety_wit_78
  proof_of_solver_safety_wit_79 : solver_safety_wit_79
  proof_of_solver_safety_wit_80 : solver_safety_wit_80
  proof_of_solver_safety_wit_81 : solver_safety_wit_81
  proof_of_solver_safety_wit_82 : solver_safety_wit_82
  proof_of_solver_safety_wit_83 : solver_safety_wit_83
  proof_of_solver_safety_wit_84 : solver_safety_wit_84
  proof_of_solver_safety_wit_85 : solver_safety_wit_85
  proof_of_solver_safety_wit_86 : solver_safety_wit_86
  proof_of_solver_safety_wit_87 : solver_safety_wit_87
  proof_of_solver_safety_wit_88 : solver_safety_wit_88
  proof_of_solver_safety_wit_89 : solver_safety_wit_89
  proof_of_solver_safety_wit_90 : solver_safety_wit_90
  proof_of_solver_safety_wit_91 : solver_safety_wit_91
  proof_of_solver_safety_wit_92 : solver_safety_wit_92
  proof_of_solver_safety_wit_93 : solver_safety_wit_93
  proof_of_solver_safety_wit_94 : solver_safety_wit_94
  proof_of_solver_safety_wit_95 : solver_safety_wit_95
  proof_of_solver_safety_wit_96 : solver_safety_wit_96
  proof_of_solver_safety_wit_97 : solver_safety_wit_97
  proof_of_solver_safety_wit_98 : solver_safety_wit_98
  proof_of_solver_safety_wit_99 : solver_safety_wit_99
  proof_of_solver_safety_wit_100 : solver_safety_wit_100
  proof_of_solver_safety_wit_101 : solver_safety_wit_101
  proof_of_solver_safety_wit_102 : solver_safety_wit_102
  proof_of_solver_safety_wit_103 : solver_safety_wit_103
  proof_of_solver_safety_wit_104 : solver_safety_wit_104
  proof_of_solver_safety_wit_105 : solver_safety_wit_105
  proof_of_solver_safety_wit_106 : solver_safety_wit_106
  proof_of_solver_safety_wit_107 : solver_safety_wit_107
  proof_of_solver_safety_wit_108 : solver_safety_wit_108
  proof_of_solver_safety_wit_109 : solver_safety_wit_109
  proof_of_solver_safety_wit_110 : solver_safety_wit_110
  proof_of_solver_safety_wit_111 : solver_safety_wit_111
  proof_of_solver_safety_wit_112 : solver_safety_wit_112
  proof_of_solver_safety_wit_113 : solver_safety_wit_113
  proof_of_solver_safety_wit_114 : solver_safety_wit_114
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8
  proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9
  proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10
  proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11
  proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12
  proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13
  proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14
  proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15
  proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16
  proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17
  proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18
  proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19
  proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20
  proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21
  proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22
  proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23
  proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24
  proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25
  proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26
  proof_of_solver_partial_solve_wit_27 : solver_partial_solve_wit_27
  proof_of_solver_partial_solve_wit_28 : solver_partial_solve_wit_28
  proof_of_solver_partial_solve_wit_29 : solver_partial_solve_wit_29
  proof_of_solver_partial_solve_wit_30 : solver_partial_solve_wit_30
  proof_of_solver_partial_solve_wit_31 : solver_partial_solve_wit_31
  proof_of_solver_partial_solve_wit_32 : solver_partial_solve_wit_32
  proof_of_solver_partial_solve_wit_33 : solver_partial_solve_wit_33
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2
  proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3
  proof_of_solver_entail_wit_4_4 : solver_entail_wit_4_4
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2
  proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1
  proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2
  proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1
  proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2
  proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1
  proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2
  proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1
  proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2
  proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1
  proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2
  proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1
  proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2
  proof_of_solver_entail_wit_13_3 : solver_entail_wit_13_3
  proof_of_solver_entail_wit_13_4 : solver_entail_wit_13_4
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal
