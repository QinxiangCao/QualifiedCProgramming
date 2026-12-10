import SimpleC.SL.LeanPrinterPrelude

import SimpleC.stdlib.glibc.horspool_memmem_lib
import SimpleC.stdlib.glibc.strstr_lib
import SimpleC.stdlib.glibc.strstr_tw_bridge_lib
import SimpleC.stdlib.glibc.two_way_dynamic_lib
import SimpleC.stdlib.glibc.two_way_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.strstr_tw_bridge_goal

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

noncomputable def strstr_tw_bridge_entail_wit_1 : Prop :=
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (known : Int) (ne : Int) (nl : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH6 : (256 < nl)) (PreH7 : (nl <= known)) (PreH8 : (known <= hl)) ,
  (ucharArray.full base length bytes)
|--
  “ (hs = (base + ho)) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ” &&
  “ (256 < nl) ” &&
  “ (nl <= known) ” &&
  “ (known <= hl) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes))) ”
  &&  (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (known : Int) (ne : Int) (nl : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH6 : (256 < nl)) (PreH7 : (nl <= known)) (PreH8 : (known <= hl)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes))) ”
  &&  (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)
)

noncomputable def strstr_tw_bridge_entail_wit_1_split_goal_1 : Prop :=
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (known : Int) (ne : Int) (nl : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH6 : (256 < nl)) (PreH7 : (nl <= known)) (PreH8 : (known <= hl)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes))) ”

noncomputable def strstr_tw_bridge_entail_wit_1_split_goal_spatial : Prop :=
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (known : Int) (ne : Int) (nl : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH6 : (256 < nl)) (PreH7 : (nl <= known)) (PreH8 : (known <= hl)) ,
  (ucharArray.full base length bytes)
|--
  (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)

noncomputable def strstr_tw_bridge_entail_wit_2 : Prop :=
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (hs : Int) (ne : Int) (known : Int) (retval : Int) (ret : (Option Int)) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_post  ((@sublist Int) (ho) ((ho + hl)) (bytes)) ((@sublist Int) (no) ((no + nl)) (bytes)) ret)) (PreH2 : (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (hs) (retval) (sizeof(UCHAR))) = ret)) (PreH3 : (hs = (base + ho))) (PreH4 : (ne = (base + no))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH8 : (256 < nl)) (PreH9 : (nl <= known)) (PreH10 : (known <= hl)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes)))) ,
  (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)
|--
  “ (hs = (base + ho)) ” &&
  “ (ne = (base + no)) ” &&
  “ (nl <= known) ” &&
  “ (known <= hl) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval) ”
  &&  (ucharArray.full base length bytes)
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (hs : Int) (ne : Int) (known : Int) (retval : Int) (ret : (Option Int)) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_post  ((@sublist Int) (ho) ((ho + hl)) (bytes)) ((@sublist Int) (no) ((no + nl)) (bytes)) ret)) (PreH2 : (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (hs) (retval) (sizeof(UCHAR))) = ret)) (PreH3 : (hs = (base + ho))) (PreH4 : (ne = (base + no))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH8 : (256 < nl)) (PreH9 : (nl <= known)) (PreH10 : (known <= hl)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes)))) ,
  (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval) ”
  &&  (ucharArray.full base length bytes)
)

noncomputable def strstr_tw_bridge_entail_wit_2_split_goal_1 : Prop :=
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (hs : Int) (ne : Int) (known : Int) (retval : Int) (ret : (Option Int)) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_post  ((@sublist Int) (ho) ((ho + hl)) (bytes)) ((@sublist Int) (no) ((no + nl)) (bytes)) ret)) (PreH2 : (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (hs) (retval) (sizeof(UCHAR))) = ret)) (PreH3 : (hs = (base + ho))) (PreH4 : (ne = (base + no))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH8 : (256 < nl)) (PreH9 : (nl <= known)) (PreH10 : (known <= hl)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes)))) ,
  (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval) ”

noncomputable def strstr_tw_bridge_entail_wit_2_split_goal_spatial : Prop :=
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (hs : Int) (ne : Int) (known : Int) (retval : Int) (ret : (Option Int)) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_post  ((@sublist Int) (ho) ((ho + hl)) (bytes)) ((@sublist Int) (no) ((no + nl)) (bytes)) ret)) (PreH2 : (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (hs) (retval) (sizeof(UCHAR))) = ret)) (PreH3 : (hs = (base + ho))) (PreH4 : (ne = (base + no))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH8 : (256 < nl)) (PreH9 : (nl <= known)) (PreH10 : (known <= hl)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes)))) ,
  (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)
|--
  (ucharArray.full base length bytes)

noncomputable def strstr_tw_bridge_return_wit_1 : Prop :=
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (hs : Int) (ne : Int) (known : Int) (r : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : (nl <= known)) (PreH4 : (known <= hl)) (PreH5 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl r)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl r) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_tw_bridge_partial_solve_wit_1_pure : Prop :=
  (
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (hs : Int) (ne : Int) (known : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH6 : (256 < nl)) (PreH7 : (nl <= known)) (PreH8 : (known <= hl)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes)))) ,
  ((( &( "r" ) )) # Ptr |->_)
  ** ((( &( "nl" ) )) # Int |-> (nl))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "known" ) )) # UInt64 |-> (known))
  ** (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)
|--
  “ ((base + no) > (0 : Int)) ” &&
  “ ((base + ho) > (0 : Int)) ” &&
  “ (hl <= INT_MAX) ”
) ∨
(
forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (hs : Int) (ne : Int) (known : Int) ,
forall (PreH1 : (known <= 18446744073709551615)) (PreH2 : (known >= (0 : Int))) (PreH3 : (nl <= INT_MAX)) (PreH4 : (nl >= INT_MIN)) (PreH5 : (hs = (base + ho))) (PreH6 : (ne = (base + no))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH10 : (256 < nl)) (PreH11 : (nl <= known)) (PreH12 : (known <= hl)) (PreH13 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes)))) ,
  ((( &( "r" ) )) # Ptr |->_)
  ** ((( &( "nl" ) )) # Int |-> (nl))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "known" ) )) # UInt64 |-> (known))
  ** (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)
|--
  “ (hl <= INT_MAX) ” &&
  “ ((base + ho) > (0 : Int)) ” &&
  “ ((base + no) > (0 : Int)) ”
)

noncomputable def strstr_tw_bridge_partial_solve_wit_1_pure_split_goal_1 : Prop :=
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (hs : Int) (ne : Int) (known : Int) ,
forall (PreH1 : (known <= 18446744073709551615)) (PreH2 : (known >= (0 : Int))) (PreH3 : (nl <= INT_MAX)) (PreH4 : (nl >= INT_MIN)) (PreH5 : (hs = (base + ho))) (PreH6 : (ne = (base + no))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH10 : (256 < nl)) (PreH11 : (nl <= known)) (PreH12 : (known <= hl)) (PreH13 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes)))) ,
  ((( &( "r" ) )) # Ptr |->_)
  ** ((( &( "nl" ) )) # Int |-> (nl))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "known" ) )) # UInt64 |-> (known))
  ** (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)
|--
  “ (hl <= INT_MAX) ”

noncomputable def strstr_tw_bridge_partial_solve_wit_1_pure_split_goal_2 : Prop :=
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (hs : Int) (ne : Int) (known : Int) ,
forall (PreH1 : (known <= 18446744073709551615)) (PreH2 : (known >= (0 : Int))) (PreH3 : (nl <= INT_MAX)) (PreH4 : (nl >= INT_MIN)) (PreH5 : (hs = (base + ho))) (PreH6 : (ne = (base + no))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH10 : (256 < nl)) (PreH11 : (nl <= known)) (PreH12 : (known <= hl)) (PreH13 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes)))) ,
  ((( &( "r" ) )) # Ptr |->_)
  ** ((( &( "nl" ) )) # Int |-> (nl))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "known" ) )) # UInt64 |-> (known))
  ** (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)
|--
  “ ((base + ho) > (0 : Int)) ”

noncomputable def strstr_tw_bridge_partial_solve_wit_1_pure_split_goal_3 : Prop :=
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (hs : Int) (ne : Int) (known : Int) ,
forall (PreH1 : (known <= 18446744073709551615)) (PreH2 : (known >= (0 : Int))) (PreH3 : (nl <= INT_MAX)) (PreH4 : (nl >= INT_MIN)) (PreH5 : (hs = (base + ho))) (PreH6 : (ne = (base + no))) (PreH7 : ((0 : Int) < base)) (PreH8 : ((base + length) <= UINT_MAX)) (PreH9 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH10 : (256 < nl)) (PreH11 : (nl <= known)) (PreH12 : (known <= hl)) (PreH13 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes)))) ,
  ((( &( "r" ) )) # Ptr |->_)
  ** ((( &( "nl" ) )) # Int |-> (nl))
  ** ((( &( "hs" ) )) # Ptr |-> (hs))
  ** ((( &( "ne" ) )) # Ptr |-> (ne))
  ** ((( &( "known" ) )) # UInt64 |-> (known))
  ** (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)
|--
  “ ((base + no) > (0 : Int)) ”

noncomputable def strstr_tw_bridge_partial_solve_wit_1_aux : Prop :=
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (hs : Int) (ne : Int) (known : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH6 : (256 < nl)) (PreH7 : (nl <= known)) (PreH8 : (known <= hl)) (PreH9 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes)))) ,
  (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)
|--
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes))) ” &&
  “ (nl <= known) ” &&
  “ (known <= hl) ” &&
  “ (nl = nl) ” &&
  “ (32 < nl) ” &&
  “ (nl <= hl) ” &&
  “ (hl <= INT_MAX) ” &&
  “ (hs > (0 : Int)) ” &&
  “ (ne > (0 : Int)) ” &&
  “ (hs = (base + ho)) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ” &&
  “ (256 < nl) ” &&
  “ (nl <= known) ” &&
  “ (known <= hl) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes))) ”
  &&  (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)

noncomputable def strstr_tw_bridge_partial_solve_wit_1 : Prop := strstr_tw_bridge_partial_solve_wit_1_pure -> strstr_tw_bridge_partial_solve_wit_1_aux


structure VC_Correct : Type where
  proof_of_strstr_tw_bridge_return_wit_1 : strstr_tw_bridge_return_wit_1
  proof_of_strstr_tw_bridge_partial_solve_wit_1 : strstr_tw_bridge_partial_solve_wit_1
  proof_of_strstr_tw_bridge_entail_wit_1 : strstr_tw_bridge_entail_wit_1
  proof_of_strstr_tw_bridge_entail_wit_2 : strstr_tw_bridge_entail_wit_2
  proof_of_strstr_tw_bridge_partial_solve_wit_1_pure : strstr_tw_bridge_partial_solve_wit_1_pure

end SimpleC.stdlib.glibc.strstr_tw_bridge_goal
