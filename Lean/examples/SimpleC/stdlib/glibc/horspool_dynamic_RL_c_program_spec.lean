import SimpleC.SL.LeanPrinterPrelude
import SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.stdlib.glibc.horspool_dynamic_lib
import SimpleC.stdlib.glibc.horspool_memmem_lib
import SimpleC.stdlib.glibc.horspool_memmem_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance horspool_dynamic_RL_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.horspool_memmem_refinement.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I64)), (CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I64))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL length : Int,
ALL bytes : (List Int),
ALL hayoff : Int,
ALL needleoff : Int,
ALL haylen : Int,
ALL X : ((Option Int) -> (Unit -> Prop)),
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
  “ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_inputs  bytes length hayoff haylen needleoff ne_len) ” &&
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_search_from  (bytes) (hayoff) (haylen) (needleoff) (ne_len) ((0 : Int))) X) ”
  &&  (ucharArray.full base length bytes)))
(fun ((haystack, (hs_len, (needle, ne_len))) : Int × Int × Int × Int) (retval : Int) =>
  (“ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.MonadErr.ret Unit (Option Int)) (( SimpleC.stdlib.glibc.horspool_memmem_rel_lib.hp_ptr_result  ((base + hayoff)) (retval)))) X) ”
  &&  (ucharArray.full base length bytes))) F)

noncomputable def FnPtrSpec.horspool_memmem_refinement.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "horspool_memmem_refinement" ) ) (Specs.horspool_memmem_refinement.low_level_spec (programVariables := programVariables))

noncomputable def Specs.horspool_memmem_refinement.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I64)), (CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I64))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def FnPtrSpec.horspool_memmem_refinement.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "horspool_memmem_refinement" ) ) (Specs.horspool_memmem_refinement.high_level_spec (programVariables := programVariables))

noncomputable def Specs.__strnlen.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64))) :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL length : Int,
ALL bytes : (List Int),
ALL hayoff : Int,
ALL haylen : Int,
ALL start : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64)))
(fun ((s, count) : Int × Int) =>
  (“ (s = ((base + hayoff) + start)) ” &&
  “ ((0 : Int) <= hayoff) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start <= haylen) ” &&
  “ ((hayoff + haylen) < length) ” &&
  “ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_cstring  bytes hayoff haylen) ”
  &&  (ucharArray.full base length bytes)))
(fun ((s, count) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.glibc.horspool_dynamic_lib.hp_probe_result  haylen start count retval) ”
  &&  (ucharArray.full base length bytes))) F)

noncomputable def FnPtrSpec.__strnlen.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "__strnlen" ) ) (Specs.__strnlen.default (programVariables := programVariables))

noncomputable def Specs.memcmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL length : Int,
ALL bytes : (List Int),
ALL leftoff : Int,
ALL rightoff : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Signed I32)))
(fun ((left, (right, count)) : Int × Int × Int) =>
  (“ (left = (base + leftoff)) ” &&
  “ (right = (base + rightoff)) ” &&
  “ ((0 : Int) <= leftoff) ” &&
  “ ((0 : Int) <= rightoff) ” &&
  “ ((0 : Int) <= count) ” &&
  “ ((leftoff + count) <= length) ” &&
  “ ((rightoff + count) <= length) ”
  &&  (ucharArray.full base length bytes)))
(fun ((left, (right, count)) : Int × Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_memcmp_result  bytes leftoff rightoff count retval) ” &&
  “ (INT_MIN <= retval) ” &&
  “ (retval <= INT_MAX) ”
  &&  (ucharArray.full base length bytes))) F)

noncomputable def FnPtrSpec.memcmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memcmp" ) ) (Specs.memcmp.default (programVariables := programVariables))

noncomputable def Specs.memset.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Unsigned I64))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL address : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Unsigned I64))], (CT_pointer (CT_basic CT_void)))
(fun ((destination, (value, count)) : Int × Int × Int) =>
  (“ (destination = address) ” &&
  “ (value = (0 : Int)) ” &&
  “ (count = 256) ”
  &&  (ucharArray.undef_full address 256)))
(fun ((destination, (value, count)) : Int × Int × Int) (retval : Int) =>
  (“ (retval = destination) ”
  &&  (ucharArray.full address 256 ((@repeat_Z Int) ((0 : Int)) (256))))) F)

noncomputable def FnPtrSpec.memset.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memset" ) ) (Specs.memset.default (programVariables := programVariables))

noncomputable def Specs.hp_hash2.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_basic (CT_int Unsigned I64))) :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL length : Int,
ALL bytes : (List Int),
ALL index : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_basic (CT_int Unsigned I64)))
(fun (pointer : Int) =>
  (“ (pointer = (base + (index * sizeof(UCHAR)))) ” &&
  “ (1 <= index) ” &&
  “ (index < length) ”
  &&  (ucharArray.full base length bytes)))
(fun (pointer : Int) (retval : Int) =>
  (“ (retval = ( SimpleC.stdlib.glibc.horspool_memmem_lib.hp_hash_at  (bytes) (index))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 256) ”
  &&  (ucharArray.full base length bytes))) F)

noncomputable def FnPtrSpec.hp_hash2.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "hp_hash2" ) ) (Specs.hp_hash2.default (programVariables := programVariables))

end SimpleC.stdlib.glibc.horspool_dynamic_RL_c_program_spec
