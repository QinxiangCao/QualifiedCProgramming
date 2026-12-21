import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance string_h_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.strncat.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL dst_str : (List Int),
ALL src_str : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((dest, (src, n)) : Int × Int × Int) =>
  (“ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)))
(fun ((dest, (src, n)) : Int × Int × Int) (retval : Int) =>
  (EX out : (List Int),
  “ ( SimpleC.stdlib.string_lib.strncat_result  dst_str src_str n out) ” &&
  “ (retval = dest) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  dest out)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (out)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str))) F)

noncomputable def FnPtrSpec.strncat.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strncat" ) ) (Specs.strncat.default (programVariables := programVariables))

noncomputable def Specs.strcat.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL dst_str : (List Int),
ALL src_str : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((dest, src) : Int × Int) =>
  (“ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)))
(fun ((dest, src) : Int × Int) (retval : Int) =>
  (“ (retval = dest) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  dest (dst_str ++ src_str))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str))) F)

noncomputable def FnPtrSpec.strcat.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strcat" ) ) (Specs.strcat.default (programVariables := programVariables))

noncomputable def Specs.strncpy.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL src_str : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((dest, (src, n)) : Int × Int × Int) =>
  (“ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.undef_full dest n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)))
(fun ((dest, (src, n)) : Int × Int × Int) (retval : Int) =>
  (EX out : (List Int),
  “ ( SimpleC.stdlib.string_lib.strncpy_content  src_str n out) ” &&
  “ (retval = dest) ”
  &&  (charArray.full dest n out)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str))) F)

noncomputable def FnPtrSpec.strncpy.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strncpy" ) ) (Specs.strncpy.default (programVariables := programVariables))

noncomputable def Specs.strcpy.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL src_str : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((dest, src) : Int × Int) =>
  (“ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX) ”
  &&  (charArray.undef_full dest (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)))
(fun ((dest, src) : Int × Int) (retval : Int) =>
  (“ (retval = dest) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  dest src_str)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str))) F)

noncomputable def FnPtrSpec.strcpy.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strcpy" ) ) (Specs.strcpy.default (programVariables := programVariables))

noncomputable def Specs.strncmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL str1 : (List Int),
ALL str2 : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((s1, (s2, n)) : Int × Int × Int) =>
  (“ ( SimpleC.stdlib.string_lib.valid_string  str1) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  str2) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)))
(fun ((s1, (s2, n)) : Int × Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.string_lib.strncmp_result  str1 str2 n retval) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2))) F)

noncomputable def FnPtrSpec.strncmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strncmp" ) ) (Specs.strncmp.default (programVariables := programVariables))

noncomputable def Specs.strcmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL str1 : (List Int),
ALL str2 : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Signed I32)))
(fun ((s1, s2) : Int × Int) =>
  (“ ( SimpleC.stdlib.string_lib.valid_string  str1) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  str2) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)))
(fun ((s1, s2) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.string_lib.strcmp_result  str1 str2 retval) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2))) F)

noncomputable def FnPtrSpec.strcmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strcmp" ) ) (Specs.strcmp.default (programVariables := programVariables))

noncomputable def Specs.strchr.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL str : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((s, c) : Int × Int) =>
  (“ ( SimpleC.stdlib.string_lib.valid_string  str) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 127) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)))
(fun ((s, c) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.string_lib.strchr_result  str c retval s) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str))) F)

noncomputable def FnPtrSpec.strchr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strchr" ) ) (Specs.strchr.default (programVariables := programVariables))

noncomputable def Specs.memchr.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL bytes : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((s, (c, n)) : Int × Int × Int) =>
  (“ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 127) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.full s n bytes)))
(fun ((s, (c, n)) : Int × Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.string_lib.memchr_result  bytes c n retval s) ”
  &&  (charArray.full s n bytes))) F)

noncomputable def FnPtrSpec.memchr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memchr" ) ) (Specs.memchr.default (programVariables := programVariables))

noncomputable def Specs.memset.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((s, (c, n)) : Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 127) ”
  &&  (charArray.undef_full s n)))
(fun ((s, (c, n)) : Int × Int × Int) (retval : Int) =>
  (“ (retval = s) ”
  &&  (charArray.full s n ((@repeat_Z Int) (c) (n))))) F)

noncomputable def FnPtrSpec.memset.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memset" ) ) (Specs.memset.default (programVariables := programVariables))

noncomputable def Specs.memmove.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL bytes : (List Int),
ALL memory : (List Int),
ALL base : Int,
ALL source : Int,
ALL destination : Int,
ALL mode : Int,
ALL dest0 : Int,
ALL src0 : Int,
ALL n0 : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((dest, (src, n)) : Int × Int × Int) =>
  ((“ (dest = dest0) ” &&
  “ (src = src0) ” &&
  “ (n = n0) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (mode = 1) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  memory) ” &&
  “ ((0 : Int) <= source) ” &&
  “ ((0 : Int) <= destination) ” &&
  “ ((source + n) <= ((@Zlength Int) (memory))) ” &&
  “ ((destination + n) <= ((@Zlength Int) (memory))) ” &&
  “ (src = (base + source)) ” &&
  “ (dest = (base + destination)) ”
  &&  (charArray.full base ((@Zlength Int) (memory)) memory))
  ||
  (“ (dest = dest0) ” &&
  “ (src = src0) ” &&
  “ (n = n0) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (mode = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n) ”
  &&  (charArray.undef_full dest n)
  ** (charArray.full src n bytes))))
(fun ((dest, (src, n)) : Int × Int × Int) (retval : Int) =>
  ((“ (retval = dest0) ” &&
  “ (mode = 1) ”
  &&  (charArray.full base ((@Zlength Int) (memory)) ( SimpleC.stdlib.string_lib.memmove_content  (memory) (source) (destination) (n0))))
  ||
  (“ (retval = dest0) ” &&
  “ (mode = (0 : Int)) ”
  &&  (charArray.full dest0 n0 bytes)
  ** (charArray.full src0 n0 bytes)))) F)

noncomputable def FnPtrSpec.memmove.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memmove" ) ) (Specs.memmove.default (programVariables := programVariables))

noncomputable def Specs.memcpy.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL bytes : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((dest, (src, n)) : Int × Int × Int) =>
  (“ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.undef_full dest n)
  ** (charArray.full src n bytes)))
(fun ((dest, (src, n)) : Int × Int × Int) (retval : Int) =>
  (“ (retval = dest) ”
  &&  (charArray.full dest n bytes)
  ** (charArray.full src n bytes))) F)

noncomputable def FnPtrSpec.memcpy.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memcpy" ) ) (Specs.memcpy.default (programVariables := programVariables))

noncomputable def Specs.strlen.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL str : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Signed I32)))
(fun (s : Int) =>
  (“ ( SimpleC.stdlib.string_lib.valid_string  str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str)) < INT_MAX) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str)))
(fun (s : Int) (retval : Int) =>
  (“ (retval = ( SimpleC.stdlib.string_lib.string_length  (str))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s str))) F)

noncomputable def FnPtrSpec.strlen.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strlen" ) ) (Specs.strlen.default (programVariables := programVariables))

namespace Specs
end Specs
end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program_spec
