import SimpleC.SL.LeanPrinterPrelude
import SimpleC.stdlib.glibc.strstr_RL_c_program
import SimpleC.stdlib.glibc.horspool_dynamic_lib
import SimpleC.stdlib.glibc.horspool_memmem_lib
import SimpleC.stdlib.glibc.strstr_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.strstr_RL_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.glibc.strstr_RL_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance strstr_RL_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.strstr.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL length : Int,
ALL bytes : (List Int),
ALL ho : Int,
ALL hl : Int,
ALL no : Int,
ALL nl : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((haystack, needle) : Int × Int) =>
  (“ (haystack = (base + ho)) ” &&
  “ (needle = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ”
  &&  (ucharArray.full base length bytes)))
(fun ((haystack, needle) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval) ”
  &&  (ucharArray.full base length bytes))) F)

noncomputable def FnPtrSpec.strstr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strstr" ) ) (Specs.strstr.default (programVariables := programVariables))

noncomputable def Specs.strstr_tw_bridge.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64)), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL length : Int,
ALL bytes : (List Int),
ALL ho : Int,
ALL hl : Int,
ALL no : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64)), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic CT_void)))
(fun ((hs, (known, (ne, nl))) : Int × Int × Int × Int) =>
  (“ (hs = (base + ho)) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no nl) ” &&
  “ (256 < nl) ” &&
  “ (nl <= known) ” &&
  “ (known <= hl) ”
  &&  (ucharArray.full base length bytes)))
(fun ((hs, (known, (ne, nl))) : Int × Int × Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no nl retval) ”
  &&  (ucharArray.full base length bytes))) F)

noncomputable def FnPtrSpec.strstr_tw_bridge.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strstr_tw_bridge" ) ) (Specs.strstr_tw_bridge.default (programVariables := programVariables))

noncomputable def Specs.horspool_memmem_refinement.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I64)), (CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I64))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL length : Int,
ALL bytes : (List Int),
ALL hayoff : Int,
ALL needleoff : Int,
ALL haylen : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I64)), (CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I64))], (CT_pointer (CT_basic CT_void)))
(fun ((haystack, (hs_len, (needle, ne_len))) : Int × Int × Int × Int) =>
  (“ (haystack = (base + (hayoff * sizeof(UCHAR)))) ” &&
  “ (needle = (base + (needleoff * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= needleoff) ” &&
  “ (ne_len <= hs_len) ” &&
  “ (hs_len <= haylen) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ” &&
  “ (3 <= ne_len) ” &&
  “ (ne_len <= 256) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ((needleoff + ne_len) <= length) ” &&
  “ (length <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ”
  &&  (ucharArray.full base length bytes)))
(fun ((haystack, (hs_len, (needle, ne_len))) : Int × Int × Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base hayoff haylen needleoff ne_len retval) ”
  &&  (ucharArray.full base length bytes))) F)

noncomputable def FnPtrSpec.horspool_memmem_refinement.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "horspool_memmem_refinement" ) ) (Specs.horspool_memmem_refinement.default (programVariables := programVariables))

noncomputable def Specs.strstr3.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL length : Int,
ALL bytes : (List Int),
ALL ho : Int,
ALL hl : Int,
ALL no : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((hs, ne) : Int × Int) =>
  (“ (hs = (base + ho)) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 3) ”
  &&  (ucharArray.full base length bytes)))
(fun ((hs, ne) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no 3 retval) ”
  &&  (ucharArray.full base length bytes))) F)

noncomputable def FnPtrSpec.strstr3.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strstr3" ) ) (Specs.strstr3.default (programVariables := programVariables))

noncomputable def Specs.strstr2.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL length : Int,
ALL bytes : (List Int),
ALL ho : Int,
ALL hl : Int,
ALL no : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((hs, ne) : Int × Int) =>
  (“ (hs = (base + ho)) ” &&
  “ (ne = (base + no)) ” &&
  “ ((0 : Int) < base) ” &&
  “ ((base + length) <= UINT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_inputs  bytes length ho hl no 2) ”
  &&  (ucharArray.full base length bytes)))
(fun ((hs, ne) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_result  bytes base ho hl no 2 retval) ”
  &&  (ucharArray.full base length bytes))) F)

noncomputable def FnPtrSpec.strstr2.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strstr2" ) ) (Specs.strstr2.default (programVariables := programVariables))

noncomputable def Specs.memcmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL length : Int,
ALL bytes : (List Int),
ALL ho : Int,
ALL no : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Signed I32)))
(fun ((s, (n, count)) : Int × Int × Int) =>
  (“ (s = (base + ho)) ” &&
  “ (n = (base + no)) ” &&
  “ ((0 : Int) <= ho) ” &&
  “ ((0 : Int) <= no) ” &&
  “ ((0 : Int) <= count) ” &&
  “ ((ho + count) <= length) ” &&
  “ ((no + count) <= length) ”
  &&  (ucharArray.full base length bytes)))
(fun ((s, (n, count)) : Int × Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes ho no count retval) ”
  &&  (ucharArray.full base length bytes))) F)

noncomputable def FnPtrSpec.memcmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memcmp" ) ) (Specs.memcmp.default (programVariables := programVariables))

noncomputable def Specs.__strnlen.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64))) :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL length : Int,
ALL bytes : (List Int),
ALL ho : Int,
ALL hl : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64)))
(fun ((s, limit) : Int × Int) =>
  (“ (s = (base + ho)) ” &&
  “ ((0 : Int) <= ho) ” &&
  “ ((0 : Int) <= hl) ” &&
  “ ((ho + hl) < length) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes ho hl) ”
  &&  (ucharArray.full base length bytes)))
(fun ((s, limit) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.glibc.strstr_lib.gs_probe  hl limit retval) ”
  &&  (ucharArray.full base length bytes))) F)

noncomputable def FnPtrSpec.__strnlen.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "__strnlen" ) ) (Specs.__strnlen.default (programVariables := programVariables))

noncomputable def Specs.strlen.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Unsigned I64))) :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL length : Int,
ALL bytes : (List Int),
ALL no : Int,
ALL nl : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Unsigned I64)))
(fun (s : Int) =>
  (“ (s = (base + no)) ” &&
  “ ((0 : Int) <= no) ” &&
  “ ((0 : Int) <= nl) ” &&
  “ ((no + nl) < length) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes no nl) ”
  &&  (ucharArray.full base length bytes)))
(fun (s : Int) (retval : Int) =>
  (“ (retval = nl) ”
  &&  (ucharArray.full base length bytes))) F)

noncomputable def FnPtrSpec.strlen.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strlen" ) ) (Specs.strlen.default (programVariables := programVariables))

noncomputable def Specs.strchr.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL length : Int,
ALL bytes : (List Int),
ALL ho : Int,
ALL hl : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((s, c) : Int × Int) =>
  (“ (s = (base + ho)) ” &&
  “ ((0 : Int) <= ho) ” &&
  “ ((0 : Int) <= hl) ” &&
  “ ((ho + hl) < length) ” &&
  “ ((0 : Int) < c) ” &&
  “ (c < 256) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes ho hl) ”
  &&  (ucharArray.full base length bytes)))
(fun ((s, c) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.glibc.strstr_lib.gs_strchr  bytes base ho hl c retval) ”
  &&  (ucharArray.full base length bytes))) F)

noncomputable def FnPtrSpec.strchr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strchr" ) ) (Specs.strchr.default (programVariables := programVariables))

noncomputable def Specs.gs_read.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_basic (CT_int Unsigned I8))) :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL length : Int,
ALL bytes : (List Int),
ALL index : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_basic (CT_int Unsigned I8)))
(fun (p : Int) =>
  (“ (p = (base + index)) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index < length) ” &&
  “ ( SimpleC.stdlib.glibc.strstr_lib.gs_bytes  bytes) ”
  &&  (ucharArray.full base length bytes)))
(fun (p : Int) (retval : Int) =>
  (“ (retval = ((@Znth Int) (index) (bytes) ((0 : Int)))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ”
  &&  (ucharArray.full base length bytes))) F)

noncomputable def FnPtrSpec.gs_read.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "gs_read" ) ) (Specs.gs_read.default (programVariables := programVariables))

end SimpleC.stdlib.glibc.strstr_RL_c_program_spec
