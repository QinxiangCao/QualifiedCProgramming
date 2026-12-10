import SimpleC.SL.LeanPrinterPrelude

import SimpleC.stdlib.glibc.two_way_dynamic_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.available_goal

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

noncomputable def available_safety_wit_1 : Prop :=
  forall (bytes : (List Int)) (total : Int) (known : Int) (h : Int) (h_l : Int) (j : Int) (n_l : Int) ,
forall (PreH1 : ((j + n_l) <= known)) (PreH2 : ((0 : Int) <= known)) (PreH3 : (known <= total)) (PreH4 : (total <= INT_MAX)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= known)) (PreH7 : ((0 : Int) < n_l)) (PreH8 : (n_l <= INT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes)) ,
  ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "h_l" ) )) # Ptr |-> (h_l))
  ** ((( &( "j" ) )) # UInt64 |-> (j))
  ** ((( &( "n_l" ) )) # UInt64 |-> (n_l))
  ** ((h_l) # UInt64 |-> (known))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def available_safety_wit_2 : Prop :=
  forall (bytes : (List Int)) (total : Int) (known : Int) (h : Int) (h_l : Int) (j : Int) (n_l : Int) ,
forall (PreH1 : ((j + n_l) > known)) (PreH2 : ((0 : Int) <= known)) (PreH3 : (known <= total)) (PreH4 : (total <= INT_MAX)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= known)) (PreH7 : ((0 : Int) < n_l)) (PreH8 : (n_l <= INT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes)) ,
  ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "h_l" ) )) # Ptr |-> (h_l))
  ** ((( &( "j" ) )) # UInt64 |-> (j))
  ** ((( &( "n_l" ) )) # UInt64 |-> (n_l))
  ** ((h_l) # UInt64 |-> (known))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)
|--
  “ (512 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 512) ”

noncomputable def available_return_wit_1 : Prop :=
  forall (bytes : (List Int)) (total : Int) (known : Int) (h : Int) (h_l : Int) (j : Int) (n_l : Int) (retval : Int) ,
forall (PreH1 : ((j + n_l) > (known + retval))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_probe_result  total known (n_l + 512) retval)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= (n_l + 512))) (PreH5 : ((known + retval) <= total)) (PreH6 : ((retval < (n_l + 512)) -> ((known + retval) = total))) (PreH7 : ((j + n_l) > known)) (PreH8 : ((0 : Int) <= known)) (PreH9 : (known <= total)) (PreH10 : (total <= INT_MAX)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= known)) (PreH13 : ((0 : Int) < n_l)) (PreH14 : (n_l <= INT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes)) ,
  (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)
  ** ((h_l) # UInt64 |-> ((known + retval)))
|--
  EX next : Int,
  “ (known <= next) ” &&
  “ (next <= total) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (next = total) ” &&
  “ (total < (j + n_l)) ”
  &&  ((h_l) # UInt64 |-> (next))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)

noncomputable def available_return_wit_2 : Prop :=
  forall (bytes : (List Int)) (total : Int) (known : Int) (h : Int) (h_l : Int) (j : Int) (n_l : Int) (retval : Int) ,
forall (PreH1 : ((j + n_l) <= (known + retval))) (PreH2 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_probe_result  total known (n_l + 512) retval)) (PreH3 : ((0 : Int) <= retval)) (PreH4 : (retval <= (n_l + 512))) (PreH5 : ((known + retval) <= total)) (PreH6 : ((retval < (n_l + 512)) -> ((known + retval) = total))) (PreH7 : ((j + n_l) > known)) (PreH8 : ((0 : Int) <= known)) (PreH9 : (known <= total)) (PreH10 : (total <= INT_MAX)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= known)) (PreH13 : ((0 : Int) < n_l)) (PreH14 : (n_l <= INT_MAX)) (PreH15 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes)) ,
  (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)
  ** ((h_l) # UInt64 |-> ((known + retval)))
|--
  EX next : Int,
  “ (known <= next) ” &&
  “ (next <= total) ” &&
  “ (1 = 1) ” &&
  “ ((j + n_l) <= next) ”
  &&  ((h_l) # UInt64 |-> (next))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)

noncomputable def available_return_wit_3 : Prop :=
  forall (bytes : (List Int)) (total : Int) (known : Int) (h : Int) (h_l : Int) (j : Int) (n_l : Int) ,
forall (PreH1 : ((j + n_l) <= known)) (PreH2 : ((0 : Int) <= known)) (PreH3 : (known <= total)) (PreH4 : (total <= INT_MAX)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= known)) (PreH7 : ((0 : Int) < n_l)) (PreH8 : (n_l <= INT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes)) ,
  ((h_l) # UInt64 |-> (known))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)
|--
  EX next : Int,
  “ (known <= next) ” &&
  “ (next <= total) ” &&
  “ (1 = 1) ” &&
  “ ((j + n_l) <= next) ”
  &&  ((h_l) # UInt64 |-> (next))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)

noncomputable def available_partial_solve_wit_1 : Prop :=
  forall (bytes : (List Int)) (total : Int) (known : Int) (h : Int) (h_l : Int) (j : Int) (n_l : Int) ,
forall (PreH1 : ((j + n_l) > known)) (PreH2 : ((0 : Int) <= known)) (PreH3 : (known <= total)) (PreH4 : (total <= INT_MAX)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= known)) (PreH7 : ((0 : Int) < n_l)) (PreH8 : (n_l <= INT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes)) ,
  ((h_l) # UInt64 |-> (known))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)
|--
  “ ((h + (known * sizeof(UCHAR))) = (h + known)) ” &&
  “ ((0 : Int) <= known) ” &&
  “ (known <= total) ” &&
  “ (total <= INT_MAX) ” &&
  “ ((0 : Int) <= (n_l + 512)) ” &&
  “ ((n_l + 512) <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes) ” &&
  “ ((j + n_l) > known) ” &&
  “ ((0 : Int) <= known) ” &&
  “ (known <= total) ” &&
  “ (total <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= known) ” &&
  “ ((0 : Int) < n_l) ” &&
  “ (n_l <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes) ”
  &&  (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)
  ** ((h_l) # UInt64 |-> (known))


structure VC_Correct : Type where
  proof_of_available_safety_wit_1 : available_safety_wit_1
  proof_of_available_safety_wit_2 : available_safety_wit_2
  proof_of_available_return_wit_1 : available_return_wit_1
  proof_of_available_return_wit_2 : available_return_wit_2
  proof_of_available_return_wit_3 : available_return_wit_3
  proof_of_available_partial_solve_wit_1 : available_partial_solve_wit_1

end SimpleC.stdlib.glibc.available_goal
