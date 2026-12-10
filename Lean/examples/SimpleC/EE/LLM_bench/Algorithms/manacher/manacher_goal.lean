import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.manacher.manacher_lib
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.manacher.manacher_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.manacher.manacher_lib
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

noncomputable def longestPalindrom_safety_wit_1 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_2 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_3 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_4 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  ((( &( "id" ) )) # Int |->_)
  ** ((( &( "len" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_5 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  ((( &( "limit" ) )) # Int |->_)
  ** ((( &( "id" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "len" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_6 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  ((( &( "maxLen" ) )) # Int |->_)
  ** ((( &( "limit" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "len" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_7 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  ((( &( "maxId" ) )) # Int |->_)
  ** ((( &( "maxLen" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "limit" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "len" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_8 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  ((( &( "r" ) )) # Int |->_)
  ** ((( &( "maxId" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxLen" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "limit" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "len" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_9 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  ((( &( "mirror" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxId" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxLen" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "limit" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "len" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_10 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  ((( &( "ret" ) )) # Int |->_)
  ** ((( &( "mirror" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxId" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxLen" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "limit" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "len" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_11 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  (intArray.undef_full ( &( "p" ) ) 2003)
  ** (charArray.undef_full ( &( "s2" ) ) 2003)
  ** ((( &( "ret" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "mirror" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxId" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxLen" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "limit" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "len" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_12 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  (intArray.undef_full ( &( "p" ) ) 2003)
  ** (charArray.undef_full ( &( "s2" ) ) 2003)
  ** ((( &( "ret" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "mirror" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxId" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxLen" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "limit" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "len" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_13 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  (((( &( "p" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full ( &( "s2" ) ) 2003)
  ** ((( &( "ret" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "mirror" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxId" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxLen" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "limit" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "len" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** (charArray.undef_full output (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_14 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  (((( &( "p" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full ( &( "s2" ) ) 2003)
  ** ((( &( "ret" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "mirror" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxId" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxLen" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "limit" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "len" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** (charArray.undef_full output (n + 1))
|--
  “ (36 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 36) ”

noncomputable def longestPalindrom_safety_wit_15 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * i) + 1) s2_pre)
  ** (charArray.undef_seg ( &( "s2" ) ) ((2 * i) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def longestPalindrom_safety_wit_16 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * i) + 1) s2_pre)
  ** (charArray.undef_seg ( &( "s2" ) ) ((2 * i) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def longestPalindrom_safety_wit_17 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * i) + 1) s2_pre)
  ** (charArray.undef_seg ( &( "s2" ) ) ((2 * i) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def longestPalindrom_safety_wit_18 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * i) + 1) s2_pre)
  ** (charArray.undef_seg ( &( "s2" ) ) ((2 * i) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_19 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * i) + 1) s2_pre)
  ** (charArray.undef_seg ( &( "s2" ) ) ((2 * i) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (35 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 35) ”

noncomputable def longestPalindrom_safety_wit_20 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (((2 * i) + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 2)) ”

noncomputable def longestPalindrom_safety_wit_21 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def longestPalindrom_safety_wit_22 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def longestPalindrom_safety_wit_23 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def longestPalindrom_safety_wit_24 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) ((((2 * i) + 1) + 1) + 1) ((s2_pre ++ (35 :: (@List.nil Int))) ++ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) ((((2 * i) + 1) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def longestPalindrom_safety_wit_25 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) ((((2 * i) + 1) + 1) + 1) ((s2_pre ++ (35 :: (@List.nil Int))) ++ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) ((((2 * i) + 1) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_26 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * i) + 1) s2_pre)
  ** (charArray.undef_seg ( &( "s2" ) ) ((2 * i) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def longestPalindrom_safety_wit_27 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * i) + 1) s2_pre)
  ** (charArray.undef_seg ( &( "s2" ) ) ((2 * i) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def longestPalindrom_safety_wit_28 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * i) + 1) s2_pre)
  ** (charArray.undef_seg ( &( "s2" ) ) ((2 * i) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def longestPalindrom_safety_wit_29 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * i) + 1) s2_pre)
  ** (charArray.undef_seg ( &( "s2" ) ) ((2 * i) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_30 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * i) + 1) s2_pre)
  ** (charArray.undef_seg ( &( "s2" ) ) ((2 * i) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (35 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 35) ”

noncomputable def longestPalindrom_safety_wit_31 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (((2 * i) + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 2)) ”

noncomputable def longestPalindrom_safety_wit_32 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def longestPalindrom_safety_wit_33 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def longestPalindrom_safety_wit_34 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def longestPalindrom_safety_wit_35 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (((2 * i) + 2)))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_36 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) ((((2 * i) + 1) + 1) + 1) ((s2_pre ++ (35 :: (@List.nil Int))) ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) ((((2 * i) + 1) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (((2 * i) + 2)))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_37 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) ((((2 * i) + 1) + 1) + 1) ((s2_pre ++ (35 :: (@List.nil Int))) ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) ((((2 * i) + 1) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (((2 * i) + 2)))
  ** ((( &( "id" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_38 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) ((((2 * i) + 1) + 1) + 1) ((s2_pre ++ (35 :: (@List.nil Int))) ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) ((((2 * i) + 1) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (((2 * i) + 2)))
  ** ((( &( "id" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "limit" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_39 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) ((((2 * i) + 1) + 1) + 1) ((s2_pre ++ (35 :: (@List.nil Int))) ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) ((((2 * i) + 1) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (((2 * i) + 2)))
  ** ((( &( "id" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "limit" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxLen" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_40 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) ((((2 * i) + 1) + 1) + 1) ((s2_pre ++ (35 :: (@List.nil Int))) ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) ((((2 * i) + 1) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "len" ) )) # Int |-> (((2 * i) + 2)))
  ** ((( &( "id" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "limit" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxLen" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "maxId" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_41 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : ((0 : Int) <= id)) (PreH11 : (id < i)) (PreH12 : ((0 : Int) <= limit)) (PreH13 : (limit <= len)) (PreH14 : ((0 : Int) <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : ((0 : Int) <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = (0 : Int))) (PreH19 : (r = (0 : Int))) (PreH20 : (mirror = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  “ (((2 * id) - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * id) - i)) ”

noncomputable def longestPalindrom_safety_wit_42 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : ((0 : Int) <= id)) (PreH11 : (id < i)) (PreH12 : ((0 : Int) <= limit)) (PreH13 : (limit <= len)) (PreH14 : ((0 : Int) <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : ((0 : Int) <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = (0 : Int))) (PreH19 : (r = (0 : Int))) (PreH20 : (mirror = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  “ ((2 * id) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * id)) ”

noncomputable def longestPalindrom_safety_wit_43 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : ((0 : Int) <= id)) (PreH11 : (id < i)) (PreH12 : ((0 : Int) <= limit)) (PreH13 : (limit <= len)) (PreH14 : ((0 : Int) <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : ((0 : Int) <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = (0 : Int))) (PreH19 : (r = (0 : Int))) (PreH20 : (mirror = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def longestPalindrom_safety_wit_44 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((@Forall Int) AlnumCode str)) (PreH2 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= i)) (PreH7 : (i < len)) (PreH8 : ((0 : Int) <= id)) (PreH9 : (id < i)) (PreH10 : ((0 : Int) <= mirror)) (PreH11 : (mirror < i)) (PreH12 : (mirror = ((2 * id) - i))) (PreH13 : (i < limit)) (PreH14 : (limit <= len)) (PreH15 : ((0 : Int) <= maxLen)) (PreH16 : (maxLen <= n)) (PreH17 : ((0 : Int) <= maxId)) (PreH18 : (maxId < len)) (PreH19 : (j = (0 : Int))) (PreH20 : (r = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  “ ((limit - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (limit - i)) ”

noncomputable def longestPalindrom_safety_wit_45 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) >= (limit - i))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id) - i))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (r = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  “ ((limit - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (limit - i)) ”

noncomputable def longestPalindrom_safety_wit_46 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : ((0 : Int) <= id)) (PreH11 : (id < i)) (PreH12 : ((0 : Int) <= limit)) (PreH13 : (limit <= len)) (PreH14 : ((0 : Int) <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : ((0 : Int) <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = (0 : Int))) (PreH19 : (r = (0 : Int))) (PreH20 : (mirror = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_47 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((@Forall Int) AlnumCode str)) (PreH2 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= i)) (PreH7 : (i < len)) (PreH8 : (1 <= r)) (PreH9 : ((0 : Int) <= (i - r))) (PreH10 : ((i + r) <= len)) (PreH11 : ((0 : Int) <= id)) (PreH12 : (id < i)) (PreH13 : ((0 : Int) <= limit)) (PreH14 : (limit <= len)) (PreH15 : ((0 : Int) <= maxLen)) (PreH16 : (maxLen <= n)) (PreH17 : ((0 : Int) <= maxId)) (PreH18 : (maxId < len)) (PreH19 : (j = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : ((0 : Int) <= mirror)) (PreH22 : (mirror < len)) (PreH23 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((i - r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - r)) ”

noncomputable def longestPalindrom_safety_wit_48 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((@Forall Int) AlnumCode str)) (PreH2 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= i)) (PreH7 : (i < len)) (PreH8 : (1 <= r)) (PreH9 : ((0 : Int) <= (i - r))) (PreH10 : ((i + r) <= len)) (PreH11 : ((0 : Int) <= id)) (PreH12 : (id < i)) (PreH13 : ((0 : Int) <= limit)) (PreH14 : (limit <= len)) (PreH15 : ((0 : Int) <= maxLen)) (PreH16 : (maxLen <= n)) (PreH17 : ((0 : Int) <= maxId)) (PreH18 : (maxId < len)) (PreH19 : (j = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : ((0 : Int) <= mirror)) (PreH22 : (mirror < len)) (PreH23 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((i + r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + r)) ”

noncomputable def longestPalindrom_safety_wit_49 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) = (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (1 <= r)) (PreH10 : ((0 : Int) <= (i - r))) (PreH11 : ((i + r) <= len)) (PreH12 : ((0 : Int) <= id)) (PreH13 : (id < i)) (PreH14 : ((0 : Int) <= limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : ((0 : Int) <= mirror)) (PreH23 : (mirror < len)) (PreH24 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def longestPalindrom_safety_wit_50 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) = (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (1 <= r)) (PreH10 : ((0 : Int) <= (i - r))) (PreH11 : ((i + r) <= len)) (PreH12 : ((0 : Int) <= id)) (PreH13 : (id < i)) (PreH14 : ((0 : Int) <= limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : ((0 : Int) <= mirror)) (PreH23 : (mirror < len)) (PreH24 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_51 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (1 <= r)) (PreH10 : ((0 : Int) <= (i - r))) (PreH11 : ((i + r) <= len)) (PreH12 : ((0 : Int) <= id)) (PreH13 : (id < i)) (PreH14 : ((0 : Int) <= limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : ((0 : Int) <= mirror)) (PreH23 : (mirror < len)) (PreH24 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((i + r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + r)) ”

noncomputable def longestPalindrom_safety_wit_52 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((i + r) > limit)) (PreH2 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i < len)) (PreH10 : (1 <= r)) (PreH11 : ((0 : Int) <= (i - r))) (PreH12 : ((i + r) <= len)) (PreH13 : ((0 : Int) <= id)) (PreH14 : (id < i)) (PreH15 : ((0 : Int) <= limit)) (PreH16 : (limit <= len)) (PreH17 : ((0 : Int) <= maxLen)) (PreH18 : (maxLen <= n)) (PreH19 : ((0 : Int) <= maxId)) (PreH20 : (maxId < len)) (PreH21 : (j = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : ((0 : Int) <= mirror)) (PreH24 : (mirror < len)) (PreH25 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((i + r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + r)) ”

noncomputable def longestPalindrom_safety_wit_53 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((i + r) > limit)) (PreH2 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i < len)) (PreH10 : (1 <= r)) (PreH11 : ((0 : Int) <= (i - r))) (PreH12 : ((i + r) <= len)) (PreH13 : ((0 : Int) <= id)) (PreH14 : (id < i)) (PreH15 : ((0 : Int) <= limit)) (PreH16 : (limit <= len)) (PreH17 : ((0 : Int) <= maxLen)) (PreH18 : (maxLen <= n)) (PreH19 : ((0 : Int) <= maxId)) (PreH20 : (maxId < len)) (PreH21 : (j = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : ((0 : Int) <= mirror)) (PreH24 : (mirror < len)) (PreH25 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "id" ) )) # Int |-> (i))
  ** ((( &( "limit" ) )) # Int |-> ((i + r)))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((r - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r - 1)) ”

noncomputable def longestPalindrom_safety_wit_54 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((i + r) > limit)) (PreH2 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i < len)) (PreH10 : (1 <= r)) (PreH11 : ((0 : Int) <= (i - r))) (PreH12 : ((i + r) <= len)) (PreH13 : ((0 : Int) <= id)) (PreH14 : (id < i)) (PreH15 : ((0 : Int) <= limit)) (PreH16 : (limit <= len)) (PreH17 : ((0 : Int) <= maxLen)) (PreH18 : (maxLen <= n)) (PreH19 : ((0 : Int) <= maxId)) (PreH20 : (maxId < len)) (PreH21 : (j = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : ((0 : Int) <= mirror)) (PreH24 : (mirror < len)) (PreH25 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "id" ) )) # Int |-> (i))
  ** ((( &( "limit" ) )) # Int |-> ((i + r)))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_55 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((i + r) <= limit)) (PreH2 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i < len)) (PreH10 : (1 <= r)) (PreH11 : ((0 : Int) <= (i - r))) (PreH12 : ((i + r) <= len)) (PreH13 : ((0 : Int) <= id)) (PreH14 : (id < i)) (PreH15 : ((0 : Int) <= limit)) (PreH16 : (limit <= len)) (PreH17 : ((0 : Int) <= maxLen)) (PreH18 : (maxLen <= n)) (PreH19 : ((0 : Int) <= maxId)) (PreH20 : (maxId < len)) (PreH21 : (j = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : ((0 : Int) <= mirror)) (PreH24 : (mirror < len)) (PreH25 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((r - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r - 1)) ”

noncomputable def longestPalindrom_safety_wit_56 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((i + r) <= limit)) (PreH2 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i < len)) (PreH10 : (1 <= r)) (PreH11 : ((0 : Int) <= (i - r))) (PreH12 : ((i + r) <= len)) (PreH13 : ((0 : Int) <= id)) (PreH14 : (id < i)) (PreH15 : ((0 : Int) <= limit)) (PreH16 : (limit <= len)) (PreH17 : ((0 : Int) <= maxLen)) (PreH18 : (maxLen <= n)) (PreH19 : ((0 : Int) <= maxId)) (PreH20 : (maxId < len)) (PreH21 : (j = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : ((0 : Int) <= mirror)) (PreH24 : (mirror < len)) (PreH25 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_57 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen < (r - 1))) (PreH2 : ((i + r) > limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((r - 1)))
  ** ((( &( "id" ) )) # Int |-> (i))
  ** ((( &( "limit" ) )) # Int |-> ((i + r)))
  ** ((( &( "maxLen" ) )) # Int |-> ((r - 1)))
  ** ((( &( "maxId" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_58 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen < (r - 1))) (PreH2 : ((i + r) <= limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((r - 1)))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> ((r - 1)))
  ** ((( &( "maxId" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_59 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen >= (r - 1))) (PreH2 : ((i + r) > limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((r - 1)))
  ** ((( &( "id" ) )) # Int |-> (i))
  ** ((( &( "limit" ) )) # Int |-> ((i + r)))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_60 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen >= (r - 1))) (PreH2 : ((i + r) <= limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((r - 1)))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_61 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen < (r - 1))) (PreH2 : ((i + r) > limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> (i))
  ** ((( &( "limit" ) )) # Int |-> ((i + r)))
  ** ((( &( "maxLen" ) )) # Int |-> ((r - 1)))
  ** ((( &( "maxId" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_62 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen < (r - 1))) (PreH2 : ((i + r) <= limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> ((r - 1)))
  ** ((( &( "maxId" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_63 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen >= (r - 1))) (PreH2 : ((i + r) > limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> (i))
  ** ((( &( "limit" ) )) # Int |-> ((i + r)))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_64 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen >= (r - 1))) (PreH2 : ((i + r) <= limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_65 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen < (r - 1))) (PreH2 : ((i + r) > limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> (i))
  ** ((( &( "limit" ) )) # Int |-> ((i + r)))
  ** ((( &( "maxLen" ) )) # Int |-> ((r - 1)))
  ** ((( &( "maxId" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> ((0 : Int)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def longestPalindrom_safety_wit_66 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen < (r - 1))) (PreH2 : ((i + r) > limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> (i))
  ** ((( &( "limit" ) )) # Int |-> ((i + r)))
  ** ((( &( "maxLen" ) )) # Int |-> ((r - 1)))
  ** ((( &( "maxId" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> ((0 : Int)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_67 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen < (r - 1))) (PreH2 : ((i + r) <= limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> ((r - 1)))
  ** ((( &( "maxId" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> ((0 : Int)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def longestPalindrom_safety_wit_68 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen < (r - 1))) (PreH2 : ((i + r) <= limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> ((r - 1)))
  ** ((( &( "maxId" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> ((0 : Int)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_69 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen >= (r - 1))) (PreH2 : ((i + r) > limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> (i))
  ** ((( &( "limit" ) )) # Int |-> ((i + r)))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> ((0 : Int)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def longestPalindrom_safety_wit_70 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen >= (r - 1))) (PreH2 : ((i + r) > limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> (i))
  ** ((( &( "limit" ) )) # Int |-> ((i + r)))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> ((0 : Int)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_71 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen >= (r - 1))) (PreH2 : ((i + r) <= limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> ((0 : Int)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def longestPalindrom_safety_wit_72 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen >= (r - 1))) (PreH2 : ((i + r) <= limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "mirror" ) )) # Int |-> ((0 : Int)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_73 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= len)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i <= len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= len)) (PreH13 : ((0 : Int) <= maxLen)) (PreH14 : (maxLen <= n)) (PreH15 : ((0 : Int) <= maxId)) (PreH16 : (maxId < len)) (PreH17 : (j = (0 : Int))) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_safety_wit_74 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= len)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i <= len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= len)) (PreH13 : ((0 : Int) <= maxLen)) (PreH14 : (maxLen <= n)) (PreH15 : ((0 : Int) <= maxId)) (PreH16 : (maxId < len)) (PreH17 : (j = (0 : Int))) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  “ ((maxId - maxLen) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (maxId - maxLen)) ”

noncomputable def longestPalindrom_safety_wit_75 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (len = ((2 * n) + 2))) (PreH4 : (1 <= maxLen)) (PreH5 : (maxLen <= n)) (PreH6 : ((0 : Int) <= (maxId - maxLen))) (PreH7 : ((maxId + maxLen) < len)) (PreH8 : ((maxId - maxLen) <= i)) (PreH9 : (i <= ((maxId + maxLen) + 1))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= maxLen)) (PreH12 : ((0 : Int) <= id)) (PreH13 : (id < len)) (PreH14 : ((0 : Int) <= limit)) (PreH15 : (limit <= len)) (PreH16 : (r = (0 : Int))) (PreH17 : (mirror = (0 : Int))) (PreH18 : (ret = (0 : Int))) (PreH19 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH20 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  “ ((maxId + maxLen) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (maxId + maxLen)) ”

noncomputable def longestPalindrom_safety_wit_76 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i <= (maxId + maxLen))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (len = ((2 * n) + 2))) (PreH5 : (1 <= maxLen)) (PreH6 : (maxLen <= n)) (PreH7 : ((0 : Int) <= (maxId - maxLen))) (PreH8 : ((maxId + maxLen) < len)) (PreH9 : ((maxId - maxLen) <= i)) (PreH10 : (i <= ((maxId + maxLen) + 1))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= maxLen)) (PreH13 : ((0 : Int) <= id)) (PreH14 : (id < len)) (PreH15 : ((0 : Int) <= limit)) (PreH16 : (limit <= len)) (PreH17 : (r = (0 : Int))) (PreH18 : (mirror = (0 : Int))) (PreH19 : (ret = (0 : Int))) (PreH20 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH21 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  “ (35 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 35) ”

noncomputable def longestPalindrom_safety_wit_77 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) ≠ 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.full output (j + 1) (out_prefix ++ ((Znth (i - (0 : Int)) s2_full (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg output (j + 1) (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def longestPalindrom_safety_wit_78 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) ≠ 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.full output (j + 1) (out_prefix ++ ((Znth (i - (0 : Int)) s2_full (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg output (j + 1) (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_79 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) ≠ 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.full output (j + 1) (out_prefix ++ ((Znth (i - (0 : Int)) s2_full (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg output (j + 1) (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def longestPalindrom_safety_wit_80 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) ≠ 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.full output (j + 1) (out_prefix ++ ((Znth (i - (0 : Int)) s2_full (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg output (j + 1) (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_81 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) = 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def longestPalindrom_safety_wit_82 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) = 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longestPalindrom_safety_wit_83 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (out_prefix : (List Int)) (j : Int) (maxLen : Int) (i : Int) (maxId : Int) (len : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (j = maxLen)) (PreH2 : (1 <= maxLen)) (PreH3 : (maxLen <= n)) (PreH4 : (n <= 1000)) (PreH5 : (i = ((maxId + maxLen) + 1))) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : ((0 : Int) <= id)) (PreH8 : (id < len)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= len)) (PreH11 : (r = (0 : Int))) (PreH12 : (mirror = (0 : Int))) (PreH13 : (ret = (0 : Int))) (PreH14 : (LongestPalindromeResult str out_prefix maxLen)) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "maxLen" ) )) # Int |-> (maxLen))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "maxId" ) )) # Int |-> (maxId))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "id" ) )) # Int |-> (id))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "mirror" ) )) # Int |-> (mirror))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "output" ) )) # Ptr |-> (output))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.undef_full ( &( "s2" ) ) 2003)
  ** (intArray.undef_full ( &( "p" ) ) 2003)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longestPalindrom_entail_wit_1 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  (((( &( "s2" ) ) + ((0 : Int) * sizeof(CHAR)))) # Char |-> (36))
  ** (charArray.undef_seg ( &( "s2" ) ) 1 2003)
  ** (((( &( "p" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
|--
  EX s2_pre : (List Int), EX p_pre : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (ManacherTransformedPrefix str s2_pre (0 : Int)) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * (0 : Int)) + 1) s2_pre)
  ** (charArray.undef_seg ( &( "s2" ) ) ((2 * (0 : Int)) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
) ∨
(
forall (str : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= INT_MAX)) (PreH2 : ((0 : Int) >= INT_MIN)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) ,
  (((( &( "s2" ) ) + ((0 : Int) * sizeof(CHAR)))) # Char |-> (36))
  ** (((( &( "p" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
|--
  EX s2_pre : (List Int), EX p_pre : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (ManacherTransformedPrefix str s2_pre (0 : Int)) ”
  &&  (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * (0 : Int)) + 1) s2_pre)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
)

noncomputable def longestPalindrom_entail_wit_2 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) ((((2 * i) + 1) + 1) + 1) ((s2_pre ++ (35 :: (@List.nil Int))) ++ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) ((((2 * i) + 1) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  EX s2_pre_2 : (List Int), EX p_pre_2 : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (j = (0 : Int)) ” &&
  “ (len = (0 : Int)) ” &&
  “ (id = (0 : Int)) ” &&
  “ (limit = (0 : Int)) ” &&
  “ (maxLen = (0 : Int)) ” &&
  “ (maxId = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherTransformedPrefix str s2_pre_2 (i + 1)) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * (i + 1)) + 1) s2_pre_2)
  ** (charArray.undef_seg ( &( "s2" ) ) ((2 * (i + 1)) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre_2)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) ((((2 * i) + 1) + 1) + 1) ((s2_pre ++ (35 :: (@List.nil Int))) ++ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int)) :: (@List.nil Int))))
|--
  EX s2_pre_2 : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (j = (0 : Int)) ” &&
  “ (len = (0 : Int)) ” &&
  “ (id = (0 : Int)) ” &&
  “ (limit = (0 : Int)) ” &&
  “ (maxLen = (0 : Int)) ” &&
  “ (maxId = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherTransformedPrefix str s2_pre_2 (i + 1)) ”
  &&  (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * (i + 1)) + 1) s2_pre_2)
)

noncomputable def longestPalindrom_entail_wit_3 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) ((((2 * i) + 1) + 1) + 1) ((s2_pre ++ (35 :: (@List.nil Int))) ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) ((((2 * i) + 1) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  EX s2_full : (List Int), EX p_cur : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((2 * i) + 2) = ((2 * n) + 2)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((2 * i) + 2)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((2 * i) + 2)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < ((2 * i) + 2)) ” &&
  “ (j = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherLoopState str s2_full ((2 * i) + 2) p_cur 1 (0 : Int) (0 : Int) (0 : Int) (0 : Int)) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 2) + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 2) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) ((((2 * i) + 1) + 1) + 1) ((s2_pre ++ (35 :: (@List.nil Int))) ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX s2_full : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((2 * i) + 2) = ((2 * n) + 2)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((2 * i) + 2)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((2 * i) + 2)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < ((2 * i) + 2)) ” &&
  “ (j = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherLoopState str s2_full ((2 * i) + 2) p_pre 1 (0 : Int) (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 2) + 1) s2_full)
)

noncomputable def longestPalindrom_entail_wit_4 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : ((0 : Int) <= id)) (PreH11 : (id < i)) (PreH12 : ((0 : Int) <= limit)) (PreH13 : (limit <= len)) (PreH14 : ((0 : Int) <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : ((0 : Int) <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = (0 : Int))) (PreH19 : (r = (0 : Int))) (PreH20 : (mirror = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  EX s2_full_2 : (List Int), EX p_cur_2 : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < i) ” &&
  “ ((0 : Int) <= ((2 * id) - i)) ” &&
  “ (((2 * id) - i) < i) ” &&
  “ (((2 * id) - i) = ((2 * id) - i)) ” &&
  “ (i < limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherLoopState str s2_full_2 len p_cur_2 i id limit maxId maxLen) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full_2)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur_2)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : ((0 : Int) <= id)) (PreH11 : (id < i)) (PreH12 : ((0 : Int) <= limit)) (PreH13 : (limit <= len)) (PreH14 : ((0 : Int) <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : ((0 : Int) <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = (0 : Int))) (PreH19 : (r = (0 : Int))) (PreH20 : (mirror = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  TT && emp 
|--
  “ ((0 : Int) <= ((2 * id) - i)) ”
  &&  emp
)

noncomputable def longestPalindrom_entail_wit_4_split_goal_1 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : ((0 : Int) <= id)) (PreH11 : (id < i)) (PreH12 : ((0 : Int) <= limit)) (PreH13 : (limit <= len)) (PreH14 : ((0 : Int) <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : ((0 : Int) <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = (0 : Int))) (PreH19 : (r = (0 : Int))) (PreH20 : (mirror = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  ((0 : Int) <= ((2 * id) - i))

noncomputable def longestPalindrom_entail_wit_5_1 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) < (limit - i))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id) - i))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (r = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) (p_cur ++ ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
|--
  EX s2_full_2 : (List Int), EX p_written : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= i) ” &&
  “ (i < len) ” &&
  “ (1 <= (Znth (mirror - (0 : Int)) p_cur (0 : Int))) ” &&
  “ ((0 : Int) <= (i - (Znth (mirror - (0 : Int)) p_cur (0 : Int)))) ” &&
  “ ((i + (Znth (mirror - (0 : Int)) p_cur (0 : Int))) <= len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < i) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ ((0 : Int) <= mirror) ” &&
  “ (mirror < len) ” &&
  “ (ExpansionLoopState str s2_full_2 len p_written i (Znth (mirror - (0 : Int)) p_cur (0 : Int)) id limit maxId maxLen) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full_2)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) < (limit - i))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id) - i))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (r = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  TT && emp 
|--
  “ (ExpansionLoopState str s2_full ((2 * n) + 2) (p_cur ++ ((Znth (((2 * id) - i) - (0 : Int)) p_cur (0 : Int)) :: (@List.nil Int))) i (Znth (((2 * id) - i) - (0 : Int)) p_cur (0 : Int)) id limit maxId maxLen) ” &&
  “ ((0 : Int) <= (i - (Znth (((2 * id) - i) - (0 : Int)) p_cur (0 : Int)))) ” &&
  “ (1 <= (Znth (((2 * id) - i) - (0 : Int)) p_cur (0 : Int))) ”
  &&  emp
)

noncomputable def longestPalindrom_entail_wit_5_1_split_goal_1 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) < (limit - i))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id) - i))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (r = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  (ExpansionLoopState str s2_full ((2 * n) + 2) (p_cur ++ ((Znth (((2 * id) - i) - (0 : Int)) p_cur (0 : Int)) :: (@List.nil Int))) i (Znth (((2 * id) - i) - (0 : Int)) p_cur (0 : Int)) id limit maxId maxLen)

noncomputable def longestPalindrom_entail_wit_5_1_split_goal_2 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) < (limit - i))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id) - i))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (r = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  ((0 : Int) <= (i - (Znth (((2 * id) - i) - (0 : Int)) p_cur (0 : Int))))

noncomputable def longestPalindrom_entail_wit_5_1_split_goal_3 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) < (limit - i))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id) - i))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (r = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  (1 <= (Znth (((2 * id) - i) - (0 : Int)) p_cur (0 : Int)))

noncomputable def longestPalindrom_entail_wit_5_2 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) >= (limit - i))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id) - i))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (r = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) (p_cur ++ ((limit - i) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
|--
  EX s2_full_2 : (List Int), EX p_written : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= i) ” &&
  “ (i < len) ” &&
  “ (1 <= (limit - i)) ” &&
  “ ((0 : Int) <= (i - (limit - i))) ” &&
  “ ((i + (limit - i)) <= len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < i) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ ((0 : Int) <= mirror) ” &&
  “ (mirror < len) ” &&
  “ (ExpansionLoopState str s2_full_2 len p_written i (limit - i) id limit maxId maxLen) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full_2)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) >= (limit - i))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id) - i))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (r = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  TT && emp 
|--
  “ (ExpansionLoopState str s2_full ((2 * n) + 2) (p_cur ++ ((limit - i) :: (@List.nil Int))) i (limit - i) id limit maxId maxLen) ” &&
  “ ((0 : Int) <= (i - (limit - i))) ”
  &&  emp
)

noncomputable def longestPalindrom_entail_wit_5_2_split_goal_1 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) >= (limit - i))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id) - i))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (r = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  (ExpansionLoopState str s2_full ((2 * n) + 2) (p_cur ++ ((limit - i) :: (@List.nil Int))) i (limit - i) id limit maxId maxLen)

noncomputable def longestPalindrom_entail_wit_5_2_split_goal_2 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) >= (limit - i))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id) - i))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (r = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  ((0 : Int) <= (i - (limit - i)))

noncomputable def longestPalindrom_entail_wit_5_3 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : ((0 : Int) <= id)) (PreH11 : (id < i)) (PreH12 : ((0 : Int) <= limit)) (PreH13 : (limit <= len)) (PreH14 : ((0 : Int) <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : ((0 : Int) <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = (0 : Int))) (PreH19 : (r = (0 : Int))) (PreH20 : (mirror = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) (p_cur ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
|--
  EX s2_full_2 : (List Int), EX p_written : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= i) ” &&
  “ (i < len) ” &&
  “ (1 <= 1) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i + 1) <= len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < i) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ ((0 : Int) <= mirror) ” &&
  “ (mirror < len) ” &&
  “ (ExpansionLoopState str s2_full_2 len p_written i 1 id limit maxId maxLen) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full_2)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : ((0 : Int) <= id)) (PreH11 : (id < i)) (PreH12 : ((0 : Int) <= limit)) (PreH13 : (limit <= len)) (PreH14 : ((0 : Int) <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : ((0 : Int) <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = (0 : Int))) (PreH19 : (r = (0 : Int))) (PreH20 : (mirror = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  TT && emp 
|--
  “ (ExpansionLoopState str s2_full ((2 * n) + 2) (p_cur ++ (1 :: (@List.nil Int))) i 1 id limit maxId maxLen) ”
  &&  emp
)

noncomputable def longestPalindrom_entail_wit_5_3_split_goal_1 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : ((0 : Int) <= id)) (PreH11 : (id < i)) (PreH12 : ((0 : Int) <= limit)) (PreH13 : (limit <= len)) (PreH14 : ((0 : Int) <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : ((0 : Int) <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = (0 : Int))) (PreH19 : (r = (0 : Int))) (PreH20 : (mirror = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  (ExpansionLoopState str s2_full ((2 * n) + 2) (p_cur ++ (1 :: (@List.nil Int))) i 1 id limit maxId maxLen)

noncomputable def longestPalindrom_entail_wit_6 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) = (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (1 <= r)) (PreH10 : ((0 : Int) <= (i - r))) (PreH11 : ((i + r) <= len)) (PreH12 : ((0 : Int) <= id)) (PreH13 : (id < i)) (PreH14 : ((0 : Int) <= limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : ((0 : Int) <= mirror)) (PreH23 : (mirror < len)) (PreH24 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (intArray.full ( &( "p" ) ) (i + 1) ((@replace_Znth Int) (i) ((r + 1)) (p_written)))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  EX s2_full_2 : (List Int), EX p_written_2 : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= i) ” &&
  “ (i < len) ” &&
  “ (1 <= (r + 1)) ” &&
  “ ((0 : Int) <= (i - (r + 1))) ” &&
  “ ((i + (r + 1)) <= len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < i) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ ((0 : Int) <= mirror) ” &&
  “ (mirror < len) ” &&
  “ (ExpansionLoopState str s2_full_2 len p_written_2 i (r + 1) id limit maxId maxLen) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full_2)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written_2)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) = (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (1 <= r)) (PreH10 : ((0 : Int) <= (i - r))) (PreH11 : ((i + r) <= len)) (PreH12 : ((0 : Int) <= id)) (PreH13 : (id < i)) (PreH14 : ((0 : Int) <= limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : ((0 : Int) <= mirror)) (PreH23 : (mirror < len)) (PreH24 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (intArray.full ( &( "p" ) ) (i + 1) ((@replace_Znth Int) (i) ((r + 1)) (p_written)))
|--
  EX p_written_2 : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= i) ” &&
  “ (i < len) ” &&
  “ (1 <= (r + 1)) ” &&
  “ ((0 : Int) <= (i - (r + 1))) ” &&
  “ ((i + (r + 1)) <= len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < i) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ ((0 : Int) <= mirror) ” &&
  “ (mirror < len) ” &&
  “ (ExpansionLoopState str s2_full len p_written_2 i (r + 1) id limit maxId maxLen) ”
  &&  (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written_2)
)

noncomputable def longestPalindrom_entail_wit_7_1 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen < (r - 1))) (PreH2 : ((i + r) > limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  EX s2_full_2 : (List Int), EX p_cur : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= len) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (i + 1)) ” &&
  “ ((0 : Int) <= (i + r)) ” &&
  “ ((i + r) <= len) ” &&
  “ ((0 : Int) <= (r - 1)) ” &&
  “ ((r - 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherLoopState str s2_full_2 len p_cur (i + 1) i (i + r) i (r - 1)) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full_2)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen < (r - 1))) (PreH2 : ((i + r) > limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  TT && emp 
|--
  “ (ManacherLoopState str s2_full ((2 * n) + 2) p_written (i + 1) i (i + r) i (r - 1)) ”
  &&  emp
)

noncomputable def longestPalindrom_entail_wit_7_1_split_goal_1 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen < (r - 1))) (PreH2 : ((i + r) > limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (ManacherLoopState str s2_full ((2 * n) + 2) p_written (i + 1) i (i + r) i (r - 1))

noncomputable def longestPalindrom_entail_wit_7_2 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen < (r - 1))) (PreH2 : ((i + r) <= limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  EX s2_full_2 : (List Int), EX p_cur : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < (i + 1)) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= (r - 1)) ” &&
  “ ((r - 1) <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherLoopState str s2_full_2 len p_cur (i + 1) id limit i (r - 1)) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full_2)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen < (r - 1))) (PreH2 : ((i + r) <= limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  TT && emp 
|--
  “ (ManacherLoopState str s2_full ((2 * n) + 2) p_written (i + 1) id limit i (r - 1)) ”
  &&  emp
)

noncomputable def longestPalindrom_entail_wit_7_2_split_goal_1 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen < (r - 1))) (PreH2 : ((i + r) <= limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (ManacherLoopState str s2_full ((2 * n) + 2) p_written (i + 1) id limit i (r - 1))

noncomputable def longestPalindrom_entail_wit_7_3 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen >= (r - 1))) (PreH2 : ((i + r) > limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  EX s2_full_2 : (List Int), EX p_cur : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= len) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < (i + 1)) ” &&
  “ ((0 : Int) <= (i + r)) ” &&
  “ ((i + r) <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherLoopState str s2_full_2 len p_cur (i + 1) i (i + r) maxId maxLen) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full_2)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen >= (r - 1))) (PreH2 : ((i + r) > limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  TT && emp 
|--
  “ (ManacherLoopState str s2_full ((2 * n) + 2) p_written (i + 1) i (i + r) maxId maxLen) ”
  &&  emp
)

noncomputable def longestPalindrom_entail_wit_7_3_split_goal_1 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen >= (r - 1))) (PreH2 : ((i + r) > limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (ManacherLoopState str s2_full ((2 * n) + 2) p_written (i + 1) i (i + r) maxId maxLen)

noncomputable def longestPalindrom_entail_wit_7_4 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen >= (r - 1))) (PreH2 : ((i + r) <= limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  EX s2_full_2 : (List Int), EX p_cur : (List Int),
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < (i + 1)) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherLoopState str s2_full_2 len p_cur (i + 1) id limit maxId maxLen) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full_2)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen >= (r - 1))) (PreH2 : ((i + r) <= limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  TT && emp 
|--
  “ (ManacherLoopState str s2_full ((2 * n) + 2) p_written (i + 1) id limit maxId maxLen) ”
  &&  emp
)

noncomputable def longestPalindrom_entail_wit_7_4_split_goal_1 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : (maxLen >= (r - 1))) (PreH2 : ((i + r) <= limit)) (PreH3 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) ≠ (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH4 : ((@Forall Int) AlnumCode str)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n) + 2))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : ((0 : Int) <= (i - r))) (PreH13 : ((i + r) <= len)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < i)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : ((0 : Int) <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : ((0 : Int) <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = (0 : Int))) (PreH23 : (ret = (0 : Int))) (PreH24 : ((0 : Int) <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (ManacherLoopState str s2_full ((2 * n) + 2) p_written (i + 1) id limit maxId maxLen)

noncomputable def longestPalindrom_entail_wit_8 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= len)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i <= len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= len)) (PreH13 : ((0 : Int) <= maxLen)) (PreH14 : (maxLen <= n)) (PreH15 : ((0 : Int) <= maxId)) (PreH16 : (maxId < len)) (PreH17 : (j = (0 : Int))) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  EX s2_full_2 : (List Int), EX p_done : (List Int), EX out_prefix : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= (maxId - maxLen)) ” &&
  “ ((maxId + maxLen) < len) ” &&
  “ ((maxId - maxLen) <= (maxId - maxLen)) ” &&
  “ ((maxId - maxLen) <= ((maxId + maxLen) + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < len) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (OutputCopyPrefix s2_full_2 out_prefix (maxId - maxLen) (maxId - maxLen) (0 : Int)) ” &&
  “ (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full_2)))) maxLen) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.full output (0 : Int) out_prefix)
  ** (charArray.undef_seg output (0 : Int) (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full_2)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= len)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i <= len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= limit)) (PreH12 : (limit <= len)) (PreH13 : ((0 : Int) <= maxLen)) (PreH14 : (maxLen <= n)) (PreH15 : ((0 : Int) <= maxId)) (PreH16 : (maxId < len)) (PreH17 : (j = (0 : Int))) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
|--
  EX p_done : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= (maxId - maxLen)) ” &&
  “ ((maxId + maxLen) < len) ” &&
  “ ((maxId - maxLen) <= (maxId - maxLen)) ” &&
  “ ((maxId - maxLen) <= ((maxId + maxLen) + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < len) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (OutputCopyPrefix s2_full (@List.nil Int) (maxId - maxLen) (maxId - maxLen) (0 : Int)) ” &&
  “ (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen) ”
  &&  (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
)

noncomputable def longestPalindrom_entail_wit_9_1 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) ≠ 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.full output (j + 1) (out_prefix ++ ((Znth (i - (0 : Int)) s2_full (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg output (j + 1) (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  EX s2_full_2 : (List Int), EX p_done_2 : (List Int), EX out_prefix_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= (maxId - maxLen)) ” &&
  “ ((maxId + maxLen) < len) ” &&
  “ ((maxId - maxLen) <= (i + 1)) ” &&
  “ ((i + 1) <= ((maxId + maxLen) + 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= maxLen) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < len) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (OutputCopyPrefix s2_full_2 out_prefix_2 (maxId - maxLen) (i + 1) (j + 1)) ” &&
  “ (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full_2)))) maxLen) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.full output (j + 1) out_prefix_2)
  ** (charArray.undef_seg output (j + 1) (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full_2)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done_2)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) ≠ 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  TT && emp 
|--
  “ (OutputCopyPrefix s2_full (out_prefix ++ ((Znth (i - (0 : Int)) s2_full (0 : Int)) :: (@List.nil Int))) (maxId - maxLen) (i + 1) (j + 1)) ” &&
  “ ((j + 1) <= maxLen) ”
  &&  emp
)

noncomputable def longestPalindrom_entail_wit_9_1_split_goal_1 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) ≠ 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (OutputCopyPrefix s2_full (out_prefix ++ ((Znth (i - (0 : Int)) s2_full (0 : Int)) :: (@List.nil Int))) (maxId - maxLen) (i + 1) (j + 1))

noncomputable def longestPalindrom_entail_wit_9_1_split_goal_2 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) ≠ 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  ((j + 1) <= maxLen)

noncomputable def longestPalindrom_entail_wit_9_2 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) = 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  EX s2_full_2 : (List Int), EX p_done_2 : (List Int), EX out_prefix_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= (maxId - maxLen)) ” &&
  “ ((maxId + maxLen) < len) ” &&
  “ ((maxId - maxLen) <= (i + 1)) ” &&
  “ ((i + 1) <= ((maxId + maxLen) + 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= maxLen) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < len) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (OutputCopyPrefix s2_full_2 out_prefix_2 (maxId - maxLen) (i + 1) j) ” &&
  “ (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full_2)))) maxLen) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.full output j out_prefix_2)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full_2)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done_2)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) = 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  TT && emp 
|--
  “ (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) (i + 1) j) ”
  &&  emp
)

noncomputable def longestPalindrom_entail_wit_9_2_split_goal_1 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) = 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) (i + 1) j)

noncomputable def longestPalindrom_entail_wit_10 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i > (maxId + maxLen))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (len = ((2 * n) + 2))) (PreH5 : (1 <= maxLen)) (PreH6 : (maxLen <= n)) (PreH7 : ((0 : Int) <= (maxId - maxLen))) (PreH8 : ((maxId + maxLen) < len)) (PreH9 : ((maxId - maxLen) <= i)) (PreH10 : (i <= ((maxId + maxLen) + 1))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= maxLen)) (PreH13 : ((0 : Int) <= id)) (PreH14 : (id < len)) (PreH15 : ((0 : Int) <= limit)) (PreH16 : (limit <= len)) (PreH17 : (r = (0 : Int))) (PreH18 : (mirror = (0 : Int))) (PreH19 : (ret = (0 : Int))) (PreH20 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH21 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  EX out_prefix_2 : (List Int),
  “ (j = maxLen) ” &&
  “ (1 <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ (n <= 1000) ” &&
  “ (i = ((maxId + maxLen) + 1)) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < len) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (LongestPalindromeResult str out_prefix_2 maxLen) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.full output j out_prefix_2)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.undef_full ( &( "s2" ) ) 2003)
  ** (intArray.undef_full ( &( "p" ) ) 2003)
) ∨
(
forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i > (maxId + maxLen))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (len = ((2 * n) + 2))) (PreH5 : (1 <= maxLen)) (PreH6 : (maxLen <= n)) (PreH7 : ((0 : Int) <= (maxId - maxLen))) (PreH8 : ((maxId + maxLen) < len)) (PreH9 : ((maxId - maxLen) <= i)) (PreH10 : (i <= ((maxId + maxLen) + 1))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= maxLen)) (PreH13 : ((0 : Int) <= id)) (PreH14 : (id < len)) (PreH15 : ((0 : Int) <= limit)) (PreH16 : (limit <= len)) (PreH17 : (r = (0 : Int))) (PreH18 : (mirror = (0 : Int))) (PreH19 : (ret = (0 : Int))) (PreH20 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH21 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  “ (LongestPalindromeResult str out_prefix maxLen) ” &&
  “ (j = maxLen) ”
  &&  (charArray.undef_full ( &( "s2" ) ) 2003)
  ** (intArray.undef_full ( &( "p" ) ) 2003)
)

noncomputable def longestPalindrom_entail_wit_10_split_goal_1 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i > (maxId + maxLen))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (len = ((2 * n) + 2))) (PreH5 : (1 <= maxLen)) (PreH6 : (maxLen <= n)) (PreH7 : ((0 : Int) <= (maxId - maxLen))) (PreH8 : ((maxId + maxLen) < len)) (PreH9 : ((maxId - maxLen) <= i)) (PreH10 : (i <= ((maxId + maxLen) + 1))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= maxLen)) (PreH13 : ((0 : Int) <= id)) (PreH14 : (id < len)) (PreH15 : ((0 : Int) <= limit)) (PreH16 : (limit <= len)) (PreH17 : (r = (0 : Int))) (PreH18 : (mirror = (0 : Int))) (PreH19 : (ret = (0 : Int))) (PreH20 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH21 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  “ (LongestPalindromeResult str out_prefix maxLen) ”

noncomputable def longestPalindrom_entail_wit_10_split_goal_2 : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i > (maxId + maxLen))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (len = ((2 * n) + 2))) (PreH5 : (1 <= maxLen)) (PreH6 : (maxLen <= n)) (PreH7 : ((0 : Int) <= (maxId - maxLen))) (PreH8 : ((maxId + maxLen) < len)) (PreH9 : ((maxId - maxLen) <= i)) (PreH10 : (i <= ((maxId + maxLen) + 1))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= maxLen)) (PreH13 : ((0 : Int) <= id)) (PreH14 : (id < len)) (PreH15 : ((0 : Int) <= limit)) (PreH16 : (limit <= len)) (PreH17 : (r = (0 : Int))) (PreH18 : (mirror = (0 : Int))) (PreH19 : (ret = (0 : Int))) (PreH20 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH21 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  “ (j = maxLen) ”

noncomputable def longestPalindrom_entail_wit_10_split_goal_spatial : Prop :=
  forall (str : (List Int)) (n : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i > (maxId + maxLen))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (len = ((2 * n) + 2))) (PreH5 : (1 <= maxLen)) (PreH6 : (maxLen <= n)) (PreH7 : ((0 : Int) <= (maxId - maxLen))) (PreH8 : ((maxId + maxLen) < len)) (PreH9 : ((maxId - maxLen) <= i)) (PreH10 : (i <= ((maxId + maxLen) + 1))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= maxLen)) (PreH13 : ((0 : Int) <= id)) (PreH14 : (id < len)) (PreH15 : ((0 : Int) <= limit)) (PreH16 : (limit <= len)) (PreH17 : (r = (0 : Int))) (PreH18 : (mirror = (0 : Int))) (PreH19 : (ret = (0 : Int))) (PreH20 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH21 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  (charArray.undef_full ( &( "s2" ) ) 2003)
  ** (intArray.undef_full ( &( "p" ) ) 2003)

noncomputable def longestPalindrom_return_wit_1 : Prop :=
  (
forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (out_prefix : (List Int)) (j : Int) (maxLen : Int) (i : Int) (maxId : Int) (len : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (j = maxLen)) (PreH2 : (1 <= maxLen)) (PreH3 : (maxLen <= n)) (PreH4 : (n <= 1000)) (PreH5 : (i = ((maxId + maxLen) + 1))) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : ((0 : Int) <= id)) (PreH8 : (id < len)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= len)) (PreH11 : (r = (0 : Int))) (PreH12 : (mirror = (0 : Int))) (PreH13 : (ret = (0 : Int))) (PreH14 : (LongestPalindromeResult str out_prefix maxLen)) ,
  (charArray.full output (j + 1) (out_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg output (j + 1) (n + 1))
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
|--
  EX out : (List Int),
  “ (LongestPalindromeResult str out maxLen) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.full output (maxLen + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg output (maxLen + 1) (n + 1))
) ∨
(
forall (str : (List Int)) (n : Int) (output : Int) (out_prefix : (List Int)) (j : Int) (maxLen : Int) (i : Int) (maxId : Int) (len : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (j = maxLen)) (PreH2 : (1 <= maxLen)) (PreH3 : (maxLen <= n)) (PreH4 : (n <= 1000)) (PreH5 : (i = ((maxId + maxLen) + 1))) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : ((0 : Int) <= id)) (PreH8 : (id < len)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= len)) (PreH11 : (r = (0 : Int))) (PreH12 : (mirror = (0 : Int))) (PreH13 : (ret = (0 : Int))) (PreH14 : (LongestPalindromeResult str out_prefix maxLen)) ,
  (charArray.full output (j + 1) (out_prefix ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX out : (List Int),
  “ (LongestPalindromeResult str out maxLen) ”
  &&  (charArray.full output (maxLen + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
)

noncomputable def longestPalindrom_partial_solve_wit_1 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  (intArray.undef_full ( &( "p" ) ) 2003)
  ** (charArray.undef_full ( &( "s2" ) ) 2003)
  ** ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  str) ” &&
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ”
  &&  (((( &( "p" ) ) + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full ( &( "s2" ) ) 2003)
  ** (charArray.undef_full output (n + 1))

noncomputable def longestPalindrom_partial_solve_wit_2 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) ,
  (((( &( "p" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full ( &( "s2" ) ) 2003)
  ** (charArray.undef_full output (n + 1))
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  str) ” &&
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ”
  &&  (((( &( "s2" ) ) + ((0 : Int) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg ( &( "s2" ) ) 1 2003)
  ** (((( &( "p" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))

noncomputable def longestPalindrom_partial_solve_wit_3 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * i) + 1) s2_pre)
  ** (charArray.undef_seg ( &( "s2" ) ) ((2 * i) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (i < n) ” &&
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (j = (0 : Int)) ” &&
  “ (len = (0 : Int)) ” &&
  “ (id = (0 : Int)) ” &&
  “ (limit = (0 : Int)) ” &&
  “ (maxLen = (0 : Int)) ” &&
  “ (maxId = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherTransformedPrefix str s2_pre i) ”
  &&  (((( &( "s2" ) ) + (((2 * i) + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * i) + 1) s2_pre)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)

noncomputable def longestPalindrom_partial_solve_wit_4 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (i < n) ” &&
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (j = (0 : Int)) ” &&
  “ (len = (0 : Int)) ” &&
  “ (id = (0 : Int)) ” &&
  “ (limit = (0 : Int)) ” &&
  “ (maxLen = (0 : Int)) ” &&
  “ (maxId = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherTransformedPrefix str s2_pre i) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str)) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)

noncomputable def longestPalindrom_partial_solve_wit_5 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (i < n) ” &&
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (j = (0 : Int)) ” &&
  “ (len = (0 : Int)) ” &&
  “ (id = (0 : Int)) ” &&
  “ (limit = (0 : Int)) ” &&
  “ (maxLen = (0 : Int)) ” &&
  “ (maxId = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherTransformedPrefix str s2_pre i) ”
  &&  (((( &( "s2" ) ) + (((2 * i) + 2) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_missing_i ( &( "s2" ) ) ((2 * i) + 2) (((2 * i) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)

noncomputable def longestPalindrom_partial_solve_wit_6 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * i) + 1) s2_pre)
  ** (charArray.undef_seg ( &( "s2" ) ) ((2 * i) + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (i >= n) ” &&
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (j = (0 : Int)) ” &&
  “ (len = (0 : Int)) ” &&
  “ (id = (0 : Int)) ” &&
  “ (limit = (0 : Int)) ” &&
  “ (maxLen = (0 : Int)) ” &&
  “ (maxId = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherTransformedPrefix str s2_pre i) ”
  &&  (((( &( "s2" ) ) + (((2 * i) + 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) ((2 * i) + 1) s2_pre)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)

noncomputable def longestPalindrom_partial_solve_wit_7 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_pre : (List Int)) (p_pre : (List Int)) (i : Int) (j : Int) (len : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (j = (0 : Int))) (PreH9 : (len = (0 : Int))) (PreH10 : (id = (0 : Int))) (PreH11 : (limit = (0 : Int))) (PreH12 : (maxLen = (0 : Int))) (PreH13 : (maxId = (0 : Int))) (PreH14 : (r = (0 : Int))) (PreH15 : (mirror = (0 : Int))) (PreH16 : (ret = (0 : Int))) (PreH17 : (ManacherTransformedPrefix str s2_pre i)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.undef_seg ( &( "s2" ) ) (((2 * i) + 1) + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)
|--
  “ (i >= n) ” &&
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (j = (0 : Int)) ” &&
  “ (len = (0 : Int)) ” &&
  “ (id = (0 : Int)) ” &&
  “ (limit = (0 : Int)) ” &&
  “ (maxLen = (0 : Int)) ” &&
  “ (maxId = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherTransformedPrefix str s2_pre i) ”
  &&  (((( &( "s2" ) ) + (((2 * i) + 2) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_missing_i ( &( "s2" ) ) ((2 * i) + 2) (((2 * i) + 1) + 1) 2003)
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (((2 * i) + 1) + 1) (s2_pre ++ (35 :: (@List.nil Int))))
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (intArray.seg ( &( "p" ) ) (0 : Int) 1 p_pre)
  ** (intArray.undef_seg ( &( "p" ) ) 1 2003)

noncomputable def longestPalindrom_partial_solve_wit_8 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((@Forall Int) AlnumCode str)) (PreH2 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= i)) (PreH7 : (i < len)) (PreH8 : ((0 : Int) <= id)) (PreH9 : (id < i)) (PreH10 : ((0 : Int) <= mirror)) (PreH11 : (mirror < i)) (PreH12 : (mirror = ((2 * id) - i))) (PreH13 : (i < limit)) (PreH14 : (limit <= len)) (PreH15 : ((0 : Int) <= maxLen)) (PreH16 : (maxLen <= n)) (PreH17 : ((0 : Int) <= maxId)) (PreH18 : (maxId < len)) (PreH19 : (j = (0 : Int))) (PreH20 : (r = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < i) ” &&
  “ ((0 : Int) <= mirror) ” &&
  “ (mirror < i) ” &&
  “ (mirror = ((2 * id) - i)) ” &&
  “ (i < limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen) ”
  &&  (((( &( "p" ) ) + (mirror * sizeof(INT)))) # Int |-> ((Znth (mirror - (0 : Int)) p_cur (0 : Int))))
  ** (intArray.missing_i ( &( "p" ) ) mirror (0 : Int) i p_cur)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)

noncomputable def longestPalindrom_partial_solve_wit_9 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) < (limit - i))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id) - i))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (r = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  “ ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) < (limit - i)) ” &&
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < i) ” &&
  “ ((0 : Int) <= mirror) ” &&
  “ (mirror < i) ” &&
  “ (mirror = ((2 * id) - i)) ” &&
  “ (i < limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen) ”
  &&  (((( &( "p" ) ) + (mirror * sizeof(INT)))) # Int |-> ((Znth (mirror - (0 : Int)) p_cur (0 : Int))))
  ** (intArray.missing_i ( &( "p" ) ) mirror (0 : Int) i p_cur)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)

noncomputable def longestPalindrom_partial_solve_wit_10 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) < (limit - i))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id) - i))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (r = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  “ ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) < (limit - i)) ” &&
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < i) ” &&
  “ ((0 : Int) <= mirror) ” &&
  “ (mirror < i) ” &&
  “ (mirror = ((2 * id) - i)) ” &&
  “ (i < limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen) ”
  &&  (((( &( "p" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)

noncomputable def longestPalindrom_partial_solve_wit_11 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (mirror : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (ret : Int) ,
forall (PreH1 : ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) >= (limit - i))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : ((0 : Int) <= id)) (PreH10 : (id < i)) (PreH11 : ((0 : Int) <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id) - i))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (r = (0 : Int))) (PreH22 : (ret = (0 : Int))) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  “ ((Znth (mirror - (0 : Int)) p_cur (0 : Int)) >= (limit - i)) ” &&
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= i) ” &&
  “ (i < len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < i) ” &&
  “ ((0 : Int) <= mirror) ” &&
  “ (mirror < i) ” &&
  “ (mirror = ((2 * id) - i)) ” &&
  “ (i < limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen) ”
  &&  (((( &( "p" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)

noncomputable def longestPalindrom_partial_solve_wit_12 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_cur : (List Int)) (len : Int) (i : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i >= limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Int) AlnumCode str)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n) + 2))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : ((0 : Int) <= id)) (PreH11 : (id < i)) (PreH12 : ((0 : Int) <= limit)) (PreH13 : (limit <= len)) (PreH14 : ((0 : Int) <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : ((0 : Int) <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = (0 : Int))) (PreH19 : (r = (0 : Int))) (PreH20 : (mirror = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen)) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)
  ** (intArray.undef_seg ( &( "p" ) ) i 2003)
|--
  “ (i >= limit) ” &&
  “ (i < len) ” &&
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= i) ” &&
  “ (i <= len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < i) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen) ”
  &&  (((( &( "p" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) i p_cur)

noncomputable def longestPalindrom_partial_solve_wit_13 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((@Forall Int) AlnumCode str)) (PreH2 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= i)) (PreH7 : (i < len)) (PreH8 : (1 <= r)) (PreH9 : ((0 : Int) <= (i - r))) (PreH10 : ((i + r) <= len)) (PreH11 : ((0 : Int) <= id)) (PreH12 : (id < i)) (PreH13 : ((0 : Int) <= limit)) (PreH14 : (limit <= len)) (PreH15 : ((0 : Int) <= maxLen)) (PreH16 : (maxLen <= n)) (PreH17 : ((0 : Int) <= maxId)) (PreH18 : (maxId < len)) (PreH19 : (j = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : ((0 : Int) <= mirror)) (PreH22 : (mirror < len)) (PreH23 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.undef_full output (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= i) ” &&
  “ (i < len) ” &&
  “ (1 <= r) ” &&
  “ ((0 : Int) <= (i - r)) ” &&
  “ ((i + r) <= len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < i) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ ((0 : Int) <= mirror) ” &&
  “ (mirror < len) ” &&
  “ (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen) ”
  &&  (((( &( "s2" ) ) + ((i + r) * sizeof(CHAR)))) # Char |-> ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int))))
  ** (charArray.missing_i ( &( "s2" ) ) (i + r) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)

noncomputable def longestPalindrom_partial_solve_wit_14 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((@Forall Int) AlnumCode str)) (PreH2 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= i)) (PreH7 : (i < len)) (PreH8 : (1 <= r)) (PreH9 : ((0 : Int) <= (i - r))) (PreH10 : ((i + r) <= len)) (PreH11 : ((0 : Int) <= id)) (PreH12 : (id < i)) (PreH13 : ((0 : Int) <= limit)) (PreH14 : (limit <= len)) (PreH15 : ((0 : Int) <= maxLen)) (PreH16 : (maxLen <= n)) (PreH17 : ((0 : Int) <= maxId)) (PreH18 : (maxId < len)) (PreH19 : (j = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : ((0 : Int) <= mirror)) (PreH22 : (mirror < len)) (PreH23 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= i) ” &&
  “ (i < len) ” &&
  “ (1 <= r) ” &&
  “ ((0 : Int) <= (i - r)) ” &&
  “ ((i + r) <= len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < i) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ ((0 : Int) <= mirror) ” &&
  “ (mirror < len) ” &&
  “ (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen) ”
  &&  (((( &( "s2" ) ) + ((i - r) * sizeof(CHAR)))) # Char |-> ((Znth ((i - r) - (0 : Int)) s2_full (0 : Int))))
  ** (charArray.missing_i ( &( "s2" ) ) (i - r) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)

noncomputable def longestPalindrom_partial_solve_wit_15 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_written : (List Int)) (len : Int) (i : Int) (r : Int) (id : Int) (limit : Int) (maxLen : Int) (maxId : Int) (j : Int) (ret : Int) (mirror : Int) ,
forall (PreH1 : ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) = (Znth ((i - r) - (0 : Int)) s2_full (0 : Int)))) (PreH2 : ((@Forall Int) AlnumCode str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (1 <= r)) (PreH10 : ((0 : Int) <= (i - r))) (PreH11 : ((i + r) <= len)) (PreH12 : ((0 : Int) <= id)) (PreH13 : (id < i)) (PreH14 : ((0 : Int) <= limit)) (PreH15 : (limit <= len)) (PreH16 : ((0 : Int) <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : ((0 : Int) <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = (0 : Int))) (PreH21 : (ret = (0 : Int))) (PreH22 : ((0 : Int) <= mirror)) (PreH23 : (mirror < len)) (PreH24 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) (i + 1) p_written)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)
|--
  “ ((Znth ((i + r) - (0 : Int)) s2_full (0 : Int)) = (Znth ((i - r) - (0 : Int)) s2_full (0 : Int))) ” &&
  “ ((@Forall Int) AlnumCode str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= i) ” &&
  “ (i < len) ” &&
  “ (1 <= r) ” &&
  “ ((0 : Int) <= (i - r)) ” &&
  “ ((i + r) <= len) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < i) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ ((0 : Int) <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= maxId) ” &&
  “ (maxId < len) ” &&
  “ (j = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ ((0 : Int) <= mirror) ” &&
  “ (mirror < len) ” &&
  “ (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen) ”
  &&  (((( &( "p" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "p" ) ) i (0 : Int) (i + 1) p_written)
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.undef_full output (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.undef_seg ( &( "p" ) ) (i + 1) 2003)

noncomputable def longestPalindrom_partial_solve_wit_16 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (i <= (maxId + maxLen))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (len = ((2 * n) + 2))) (PreH5 : (1 <= maxLen)) (PreH6 : (maxLen <= n)) (PreH7 : ((0 : Int) <= (maxId - maxLen))) (PreH8 : ((maxId + maxLen) < len)) (PreH9 : ((maxId - maxLen) <= i)) (PreH10 : (i <= ((maxId + maxLen) + 1))) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= maxLen)) (PreH13 : ((0 : Int) <= id)) (PreH14 : (id < len)) (PreH15 : ((0 : Int) <= limit)) (PreH16 : (limit <= len)) (PreH17 : (r = (0 : Int))) (PreH18 : (mirror = (0 : Int))) (PreH19 : (ret = (0 : Int))) (PreH20 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH21 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  “ (i <= (maxId + maxLen)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= (maxId - maxLen)) ” &&
  “ ((maxId + maxLen) < len) ” &&
  “ ((maxId - maxLen) <= i) ” &&
  “ (i <= ((maxId + maxLen) + 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= maxLen) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < len) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j) ” &&
  “ (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen) ”
  &&  (((( &( "s2" ) ) + (i * sizeof(CHAR)))) # Char |-> ((Znth (i - (0 : Int)) s2_full (0 : Int))))
  ** (charArray.missing_i ( &( "s2" ) ) i (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)

noncomputable def longestPalindrom_partial_solve_wit_17 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) ≠ 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  “ ((Znth (i - (0 : Int)) s2_full (0 : Int)) ≠ 35) ” &&
  “ (i <= (maxId + maxLen)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= (maxId - maxLen)) ” &&
  “ ((maxId + maxLen) < len) ” &&
  “ ((maxId - maxLen) <= i) ” &&
  “ (i <= ((maxId + maxLen) + 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= maxLen) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < len) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j) ” &&
  “ (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen) ”
  &&  (((( &( "s2" ) ) + (i * sizeof(CHAR)))) # Char |-> ((Znth (i - (0 : Int)) s2_full (0 : Int))))
  ** (charArray.missing_i ( &( "s2" ) ) i (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)

noncomputable def longestPalindrom_partial_solve_wit_18 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (s2_full : (List Int)) (p_done : (List Int)) (out_prefix : (List Int)) (len : Int) (maxLen : Int) (maxId : Int) (i : Int) (j : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) s2_full (0 : Int)) ≠ 35)) (PreH2 : (i <= (maxId + maxLen))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n) + 2))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : ((0 : Int) <= (maxId - maxLen))) (PreH9 : ((maxId + maxLen) < len)) (PreH10 : ((maxId - maxLen) <= i)) (PreH11 : (i <= ((maxId + maxLen) + 1))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= maxLen)) (PreH14 : ((0 : Int) <= id)) (PreH15 : (id < len)) (PreH16 : ((0 : Int) <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = (0 : Int))) (PreH19 : (mirror = (0 : Int))) (PreH20 : (ret = (0 : Int))) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j)) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen)) ,
  (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)
|--
  “ ((Znth (i - (0 : Int)) s2_full (0 : Int)) ≠ 35) ” &&
  “ (i <= (maxId + maxLen)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ (1 <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ ((0 : Int) <= (maxId - maxLen)) ” &&
  “ ((maxId + maxLen) < len) ” &&
  “ ((maxId - maxLen) <= i) ” &&
  “ (i <= ((maxId + maxLen) + 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= maxLen) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < len) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (OutputCopyPrefix s2_full out_prefix (maxId - maxLen) i j) ” &&
  “ (LongestPalindromeResult str (NonHashChars (((@sublist Int) ((maxId - maxLen)) (((maxId + maxLen) + 1)) (s2_full)))) maxLen) ”
  &&  (((output + (j * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg output (j + 1) (n + 1))
  ** (charArray.seg ( &( "s2" ) ) (0 : Int) (len + 1) s2_full)
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_seg ( &( "s2" ) ) (len + 1) 2003)
  ** (intArray.seg ( &( "p" ) ) (0 : Int) len p_done)
  ** (intArray.undef_seg ( &( "p" ) ) len 2003)

noncomputable def longestPalindrom_partial_solve_wit_19 : Prop :=
  forall (str : (List Int)) (s : Int) (n : Int) (output : Int) (out_prefix : (List Int)) (j : Int) (maxLen : Int) (i : Int) (maxId : Int) (len : Int) (id : Int) (limit : Int) (r : Int) (mirror : Int) (ret : Int) ,
forall (PreH1 : (j = maxLen)) (PreH2 : (1 <= maxLen)) (PreH3 : (maxLen <= n)) (PreH4 : (n <= 1000)) (PreH5 : (i = ((maxId + maxLen) + 1))) (PreH6 : (len = ((2 * n) + 2))) (PreH7 : ((0 : Int) <= id)) (PreH8 : (id < len)) (PreH9 : ((0 : Int) <= limit)) (PreH10 : (limit <= len)) (PreH11 : (r = (0 : Int))) (PreH12 : (mirror = (0 : Int))) (PreH13 : (ret = (0 : Int))) (PreH14 : (LongestPalindromeResult str out_prefix maxLen)) ,
  ( SimpleC.stdlib.string_lib.store_string  s str)
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_seg output j (n + 1))
  ** (charArray.undef_full ( &( "s2" ) ) 2003)
  ** (intArray.undef_full ( &( "p" ) ) 2003)
|--
  “ (j = maxLen) ” &&
  “ (1 <= maxLen) ” &&
  “ (maxLen <= n) ” &&
  “ (n <= 1000) ” &&
  “ (i = ((maxId + maxLen) + 1)) ” &&
  “ (len = ((2 * n) + 2)) ” &&
  “ ((0 : Int) <= id) ” &&
  “ (id < len) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= len) ” &&
  “ (r = (0 : Int)) ” &&
  “ (mirror = (0 : Int)) ” &&
  “ (ret = (0 : Int)) ” &&
  “ (LongestPalindromeResult str out_prefix maxLen) ”
  &&  (((output + (j * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg output (j + 1) (n + 1))
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (str)))
  ** (charArray.full output j out_prefix)
  ** (charArray.undef_full ( &( "s2" ) ) 2003)
  ** (intArray.undef_full ( &( "p" ) ) 2003)


structure VC_Correct : Type where
  proof_of_longestPalindrom_safety_wit_1 : longestPalindrom_safety_wit_1
  proof_of_longestPalindrom_safety_wit_2 : longestPalindrom_safety_wit_2
  proof_of_longestPalindrom_safety_wit_3 : longestPalindrom_safety_wit_3
  proof_of_longestPalindrom_safety_wit_4 : longestPalindrom_safety_wit_4
  proof_of_longestPalindrom_safety_wit_5 : longestPalindrom_safety_wit_5
  proof_of_longestPalindrom_safety_wit_6 : longestPalindrom_safety_wit_6
  proof_of_longestPalindrom_safety_wit_7 : longestPalindrom_safety_wit_7
  proof_of_longestPalindrom_safety_wit_8 : longestPalindrom_safety_wit_8
  proof_of_longestPalindrom_safety_wit_9 : longestPalindrom_safety_wit_9
  proof_of_longestPalindrom_safety_wit_10 : longestPalindrom_safety_wit_10
  proof_of_longestPalindrom_safety_wit_11 : longestPalindrom_safety_wit_11
  proof_of_longestPalindrom_safety_wit_12 : longestPalindrom_safety_wit_12
  proof_of_longestPalindrom_safety_wit_13 : longestPalindrom_safety_wit_13
  proof_of_longestPalindrom_safety_wit_14 : longestPalindrom_safety_wit_14
  proof_of_longestPalindrom_safety_wit_15 : longestPalindrom_safety_wit_15
  proof_of_longestPalindrom_safety_wit_16 : longestPalindrom_safety_wit_16
  proof_of_longestPalindrom_safety_wit_17 : longestPalindrom_safety_wit_17
  proof_of_longestPalindrom_safety_wit_18 : longestPalindrom_safety_wit_18
  proof_of_longestPalindrom_safety_wit_19 : longestPalindrom_safety_wit_19
  proof_of_longestPalindrom_safety_wit_20 : longestPalindrom_safety_wit_20
  proof_of_longestPalindrom_safety_wit_21 : longestPalindrom_safety_wit_21
  proof_of_longestPalindrom_safety_wit_22 : longestPalindrom_safety_wit_22
  proof_of_longestPalindrom_safety_wit_23 : longestPalindrom_safety_wit_23
  proof_of_longestPalindrom_safety_wit_24 : longestPalindrom_safety_wit_24
  proof_of_longestPalindrom_safety_wit_25 : longestPalindrom_safety_wit_25
  proof_of_longestPalindrom_safety_wit_26 : longestPalindrom_safety_wit_26
  proof_of_longestPalindrom_safety_wit_27 : longestPalindrom_safety_wit_27
  proof_of_longestPalindrom_safety_wit_28 : longestPalindrom_safety_wit_28
  proof_of_longestPalindrom_safety_wit_29 : longestPalindrom_safety_wit_29
  proof_of_longestPalindrom_safety_wit_30 : longestPalindrom_safety_wit_30
  proof_of_longestPalindrom_safety_wit_31 : longestPalindrom_safety_wit_31
  proof_of_longestPalindrom_safety_wit_32 : longestPalindrom_safety_wit_32
  proof_of_longestPalindrom_safety_wit_33 : longestPalindrom_safety_wit_33
  proof_of_longestPalindrom_safety_wit_34 : longestPalindrom_safety_wit_34
  proof_of_longestPalindrom_safety_wit_35 : longestPalindrom_safety_wit_35
  proof_of_longestPalindrom_safety_wit_36 : longestPalindrom_safety_wit_36
  proof_of_longestPalindrom_safety_wit_37 : longestPalindrom_safety_wit_37
  proof_of_longestPalindrom_safety_wit_38 : longestPalindrom_safety_wit_38
  proof_of_longestPalindrom_safety_wit_39 : longestPalindrom_safety_wit_39
  proof_of_longestPalindrom_safety_wit_40 : longestPalindrom_safety_wit_40
  proof_of_longestPalindrom_safety_wit_41 : longestPalindrom_safety_wit_41
  proof_of_longestPalindrom_safety_wit_42 : longestPalindrom_safety_wit_42
  proof_of_longestPalindrom_safety_wit_43 : longestPalindrom_safety_wit_43
  proof_of_longestPalindrom_safety_wit_44 : longestPalindrom_safety_wit_44
  proof_of_longestPalindrom_safety_wit_45 : longestPalindrom_safety_wit_45
  proof_of_longestPalindrom_safety_wit_46 : longestPalindrom_safety_wit_46
  proof_of_longestPalindrom_safety_wit_47 : longestPalindrom_safety_wit_47
  proof_of_longestPalindrom_safety_wit_48 : longestPalindrom_safety_wit_48
  proof_of_longestPalindrom_safety_wit_49 : longestPalindrom_safety_wit_49
  proof_of_longestPalindrom_safety_wit_50 : longestPalindrom_safety_wit_50
  proof_of_longestPalindrom_safety_wit_51 : longestPalindrom_safety_wit_51
  proof_of_longestPalindrom_safety_wit_52 : longestPalindrom_safety_wit_52
  proof_of_longestPalindrom_safety_wit_53 : longestPalindrom_safety_wit_53
  proof_of_longestPalindrom_safety_wit_54 : longestPalindrom_safety_wit_54
  proof_of_longestPalindrom_safety_wit_55 : longestPalindrom_safety_wit_55
  proof_of_longestPalindrom_safety_wit_56 : longestPalindrom_safety_wit_56
  proof_of_longestPalindrom_safety_wit_57 : longestPalindrom_safety_wit_57
  proof_of_longestPalindrom_safety_wit_58 : longestPalindrom_safety_wit_58
  proof_of_longestPalindrom_safety_wit_59 : longestPalindrom_safety_wit_59
  proof_of_longestPalindrom_safety_wit_60 : longestPalindrom_safety_wit_60
  proof_of_longestPalindrom_safety_wit_61 : longestPalindrom_safety_wit_61
  proof_of_longestPalindrom_safety_wit_62 : longestPalindrom_safety_wit_62
  proof_of_longestPalindrom_safety_wit_63 : longestPalindrom_safety_wit_63
  proof_of_longestPalindrom_safety_wit_64 : longestPalindrom_safety_wit_64
  proof_of_longestPalindrom_safety_wit_65 : longestPalindrom_safety_wit_65
  proof_of_longestPalindrom_safety_wit_66 : longestPalindrom_safety_wit_66
  proof_of_longestPalindrom_safety_wit_67 : longestPalindrom_safety_wit_67
  proof_of_longestPalindrom_safety_wit_68 : longestPalindrom_safety_wit_68
  proof_of_longestPalindrom_safety_wit_69 : longestPalindrom_safety_wit_69
  proof_of_longestPalindrom_safety_wit_70 : longestPalindrom_safety_wit_70
  proof_of_longestPalindrom_safety_wit_71 : longestPalindrom_safety_wit_71
  proof_of_longestPalindrom_safety_wit_72 : longestPalindrom_safety_wit_72
  proof_of_longestPalindrom_safety_wit_73 : longestPalindrom_safety_wit_73
  proof_of_longestPalindrom_safety_wit_74 : longestPalindrom_safety_wit_74
  proof_of_longestPalindrom_safety_wit_75 : longestPalindrom_safety_wit_75
  proof_of_longestPalindrom_safety_wit_76 : longestPalindrom_safety_wit_76
  proof_of_longestPalindrom_safety_wit_77 : longestPalindrom_safety_wit_77
  proof_of_longestPalindrom_safety_wit_78 : longestPalindrom_safety_wit_78
  proof_of_longestPalindrom_safety_wit_79 : longestPalindrom_safety_wit_79
  proof_of_longestPalindrom_safety_wit_80 : longestPalindrom_safety_wit_80
  proof_of_longestPalindrom_safety_wit_81 : longestPalindrom_safety_wit_81
  proof_of_longestPalindrom_safety_wit_82 : longestPalindrom_safety_wit_82
  proof_of_longestPalindrom_safety_wit_83 : longestPalindrom_safety_wit_83
  proof_of_longestPalindrom_partial_solve_wit_1 : longestPalindrom_partial_solve_wit_1
  proof_of_longestPalindrom_partial_solve_wit_2 : longestPalindrom_partial_solve_wit_2
  proof_of_longestPalindrom_partial_solve_wit_3 : longestPalindrom_partial_solve_wit_3
  proof_of_longestPalindrom_partial_solve_wit_4 : longestPalindrom_partial_solve_wit_4
  proof_of_longestPalindrom_partial_solve_wit_5 : longestPalindrom_partial_solve_wit_5
  proof_of_longestPalindrom_partial_solve_wit_6 : longestPalindrom_partial_solve_wit_6
  proof_of_longestPalindrom_partial_solve_wit_7 : longestPalindrom_partial_solve_wit_7
  proof_of_longestPalindrom_partial_solve_wit_8 : longestPalindrom_partial_solve_wit_8
  proof_of_longestPalindrom_partial_solve_wit_9 : longestPalindrom_partial_solve_wit_9
  proof_of_longestPalindrom_partial_solve_wit_10 : longestPalindrom_partial_solve_wit_10
  proof_of_longestPalindrom_partial_solve_wit_11 : longestPalindrom_partial_solve_wit_11
  proof_of_longestPalindrom_partial_solve_wit_12 : longestPalindrom_partial_solve_wit_12
  proof_of_longestPalindrom_partial_solve_wit_13 : longestPalindrom_partial_solve_wit_13
  proof_of_longestPalindrom_partial_solve_wit_14 : longestPalindrom_partial_solve_wit_14
  proof_of_longestPalindrom_partial_solve_wit_15 : longestPalindrom_partial_solve_wit_15
  proof_of_longestPalindrom_partial_solve_wit_16 : longestPalindrom_partial_solve_wit_16
  proof_of_longestPalindrom_partial_solve_wit_17 : longestPalindrom_partial_solve_wit_17
  proof_of_longestPalindrom_partial_solve_wit_18 : longestPalindrom_partial_solve_wit_18
  proof_of_longestPalindrom_partial_solve_wit_19 : longestPalindrom_partial_solve_wit_19
  proof_of_longestPalindrom_entail_wit_1 : longestPalindrom_entail_wit_1
  proof_of_longestPalindrom_entail_wit_2 : longestPalindrom_entail_wit_2
  proof_of_longestPalindrom_entail_wit_3 : longestPalindrom_entail_wit_3
  proof_of_longestPalindrom_entail_wit_4 : longestPalindrom_entail_wit_4
  proof_of_longestPalindrom_entail_wit_5_1 : longestPalindrom_entail_wit_5_1
  proof_of_longestPalindrom_entail_wit_5_2 : longestPalindrom_entail_wit_5_2
  proof_of_longestPalindrom_entail_wit_5_3 : longestPalindrom_entail_wit_5_3
  proof_of_longestPalindrom_entail_wit_6 : longestPalindrom_entail_wit_6
  proof_of_longestPalindrom_entail_wit_7_1 : longestPalindrom_entail_wit_7_1
  proof_of_longestPalindrom_entail_wit_7_2 : longestPalindrom_entail_wit_7_2
  proof_of_longestPalindrom_entail_wit_7_3 : longestPalindrom_entail_wit_7_3
  proof_of_longestPalindrom_entail_wit_7_4 : longestPalindrom_entail_wit_7_4
  proof_of_longestPalindrom_entail_wit_8 : longestPalindrom_entail_wit_8
  proof_of_longestPalindrom_entail_wit_9_1 : longestPalindrom_entail_wit_9_1
  proof_of_longestPalindrom_entail_wit_9_2 : longestPalindrom_entail_wit_9_2
  proof_of_longestPalindrom_entail_wit_10 : longestPalindrom_entail_wit_10
  proof_of_longestPalindrom_return_wit_1 : longestPalindrom_return_wit_1

end SimpleC.EE.LLM_bench.Algorithms.manacher.manacher_goal
