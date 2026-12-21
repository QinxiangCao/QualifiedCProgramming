import SimpleC.SL.LeanPrinterPrelude
import SimpleC.stdlib.glibc.strstr_tw_bridge_c_program
import SimpleC.stdlib.glibc.strstr_tw_bridge_c_program_spec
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
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.glibc.strstr_tw_bridge_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.stdlib.glibc.strstr_tw_bridge_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance strstr_tw_bridge_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def strstr_tw_bridge_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_tw_bridge_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def strstr_tw_bridge_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_tw_bridge_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (known : Int) (ne : Int) (nl : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH6 : (256 < nl)) (PreH7 : (nl <= known)) (PreH8 : (known <= hl)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes))) ”

noncomputable def strstr_tw_bridge_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_tw_bridge_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (hs : Int) (known : Int) (ne : Int) (nl : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : ((0 : Int) < base)) (PreH4 : ((base + length) <= UINT_MAX)) (PreH5 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH6 : (256 < nl)) (PreH7 : (nl <= known)) (PreH8 : (known <= hl)) ,
  (ucharArray.full base length bytes)
|--
  (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)

noncomputable def strstr_tw_bridge_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_tw_bridge_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def strstr_tw_bridge_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_tw_bridge_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (hs : Int) (ne : Int) (known : Int) (retval : Int) (ret : (Option Int)) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_post  ((@sublist Int) (ho) ((ho + hl)) (bytes)) ((@sublist Int) (no) ((no + nl)) (bytes)) ret)) (PreH2 : (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (hs) (retval) (sizeof(UCHAR))) = ret)) (PreH3 : (hs = (base + ho))) (PreH4 : (ne = (base + no))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH8 : (256 < nl)) (PreH9 : (nl <= known)) (PreH10 : (known <= hl)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes)))) ,
  (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval) ”

noncomputable def strstr_tw_bridge_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_tw_bridge_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (hs : Int) (ne : Int) (known : Int) (retval : Int) (ret : (Option Int)) ,
forall (PreH1 : ( SimpleC.stdlib.glibc.two_way_rel_lib.match_post  ((@sublist Int) (ho) ((ho + hl)) (bytes)) ((@sublist Int) (no) ((no + nl)) (bytes)) ret)) (PreH2 : (( SimpleC.stdlib.glibc.two_way_rel_lib.uchar_ptr_option_repr  (hs) (retval) (sizeof(UCHAR))) = ret)) (PreH3 : (hs = (base + ho))) (PreH4 : (ne = (base + no))) (PreH5 : ((0 : Int) < base)) (PreH6 : ((base + length) <= UINT_MAX)) (PreH7 : ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl)) (PreH8 : (256 < nl)) (PreH9 : (nl <= known)) (PreH10 : (known <= hl)) (PreH11 : ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  ((@sublist Int) (ho) ((ho + hl)) (bytes)))) ,
  (ucharArray.full hs hl ((@sublist Int) (ho) ((ho + hl)) (bytes)))
  ** (ucharArray.full ne nl ((@sublist Int) (no) ((no + nl)) (bytes)))
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  hs hl)
  ** ( SimpleC.stdlib.glibc.strstr_tw_bridge_lib.gs_tw_frame  base length bytes ho hl no nl)
|--
  (ucharArray.full base length bytes)

noncomputable def strstr_tw_bridge_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_tw_bridge_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (base : Int) (length : Int) (bytes : (List Int)) (ho : Int) (hl : Int) (no : Int) (nl : Int) (hs : Int) (ne : Int) (known : Int) (r : Int) ,
forall (PreH1 : (hs = (base + ho))) (PreH2 : (ne = (base + no))) (PreH3 : (nl <= known)) (PreH4 : (known <= hl)) (PreH5 : ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl r)) ,
  (ucharArray.full base length bytes)
|--
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl r) ”
  &&  (ucharArray.full base length bytes)

noncomputable def strstr_tw_bridge_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_tw_bridge_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def strstr_tw_bridge_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_tw_bridge_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def strstr_tw_bridge_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_tw_bridge_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def strstr_tw_bridge_partial_solve_wit_1_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_tw_bridge_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def strstr_tw_bridge_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_tw_bridge_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def strstr_tw_bridge_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  strstr_tw_bridge_partial_solve_wit_1_pure (programVariables := programVariables) -> strstr_tw_bridge_partial_solve_wit_1_aux (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_strstr_tw_bridge_return_wit_1 : strstr_tw_bridge_return_wit_1 (programVariables := programVariables)
  proof_of_strstr_tw_bridge_partial_solve_wit_1 : strstr_tw_bridge_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_strstr_tw_bridge_entail_wit_1 : strstr_tw_bridge_entail_wit_1 (programVariables := programVariables)
  proof_of_strstr_tw_bridge_entail_wit_2 : strstr_tw_bridge_entail_wit_2 (programVariables := programVariables)
  proof_of_strstr_tw_bridge_partial_solve_wit_1_pure : strstr_tw_bridge_partial_solve_wit_1_pure (programVariables := programVariables)

end SimpleC.stdlib.glibc.strstr_tw_bridge_goal
