import SimpleC.SL.LeanPrinterPrelude
import SimpleC.stdlib.musl.strstr_RL_c_program
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.stdlib.musl.monad.search_cursor_refinement
import SimpleC.stdlib.musl.monad.two_way_rel_lib
import SimpleC.stdlib.musl.strstr_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.musl.strstr_RL_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.musl.strstr_RL_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv va vt).cenv_ptr_size = 8 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance strstr_RL_c_program_specSacContext : SacContext := ⟨naive_C_Rules64⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch64⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private abbrev generatedRules : AggregateRules :=
  { toSeparationLogicSig := SacContext.rules,
    Arch := SacContext.arch, Endian := SacContext.endian }

private noncomputable abbrev generatedStoreString := generatedRules.store_string
private noncomputable abbrev generatedStoreStringLit := generatedRules.store_stringLit
private noncomputable abbrev charArray := naive_C_Rules64.CharArray
private noncomputable abbrev charArray2 := naive_C_Rules64.CharArray2
private noncomputable abbrev charArray3 := naive_C_Rules64.CharArray3
private noncomputable abbrev charPtrArray2 := naive_C_Rules64.CharPtrArray2
private noncomputable abbrev ucharArray := naive_C_Rules64.UCharArray
private noncomputable abbrev ucharArray2 := naive_C_Rules64.UCharArray2
private noncomputable abbrev ucharArray3 := naive_C_Rules64.UCharArray3
private noncomputable abbrev ucharPtrArray2 := naive_C_Rules64.UCharPtrArray2
private noncomputable abbrev shortArray := naive_C_Rules64.ShortArray
private noncomputable abbrev shortArray2 := naive_C_Rules64.ShortArray2
private noncomputable abbrev shortArray3 := naive_C_Rules64.ShortArray3
private noncomputable abbrev shortPtrArray2 := naive_C_Rules64.ShortPtrArray2
private noncomputable abbrev ushortArray := naive_C_Rules64.UShortArray
private noncomputable abbrev ushortArray2 := naive_C_Rules64.UShortArray2
private noncomputable abbrev ushortArray3 := naive_C_Rules64.UShortArray3
private noncomputable abbrev ushortPtrArray2 := naive_C_Rules64.UShortPtrArray2
private noncomputable abbrev intArray := naive_C_Rules64.IntArray
private noncomputable abbrev intArray2 := naive_C_Rules64.IntArray2
private noncomputable abbrev intArray3 := naive_C_Rules64.IntArray3
private noncomputable abbrev intPtrArray2 := naive_C_Rules64.IntPtrArray2
private noncomputable abbrev uintArray := naive_C_Rules64.UIntArray
private noncomputable abbrev uintArray2 := naive_C_Rules64.UIntArray2
private noncomputable abbrev uintArray3 := naive_C_Rules64.UIntArray3
private noncomputable abbrev uintPtrArray2 := naive_C_Rules64.UIntPtrArray2
private noncomputable abbrev int64Array := naive_C_Rules64.Int64Array
private noncomputable abbrev int64Array2 := naive_C_Rules64.Int64Array2
private noncomputable abbrev int64Array3 := naive_C_Rules64.Int64Array3
private noncomputable abbrev int64PtrArray2 := naive_C_Rules64.Int64PtrArray2
private noncomputable abbrev uint64Array := naive_C_Rules64.UInt64Array
private noncomputable abbrev uint64Array2 := naive_C_Rules64.UInt64Array2
private noncomputable abbrev uint64Array3 := naive_C_Rules64.UInt64Array3
private noncomputable abbrev uint64PtrArray2 := naive_C_Rules64.UInt64PtrArray2
private noncomputable abbrev boolArray := naive_C_Rules64.BoolArray
private noncomputable abbrev boolArray2 := naive_C_Rules64.BoolArray2
private noncomputable abbrev boolArray3 := naive_C_Rules64.BoolArray3
private noncomputable abbrev int128Array := naive_C_Rules64.Int128Array
private noncomputable abbrev int128Array2 := naive_C_Rules64.Int128Array2
private noncomputable abbrev int128Array3 := naive_C_Rules64.Int128Array3
private noncomputable abbrev uint128Array := naive_C_Rules64.UInt128Array
private noncomputable abbrev uint128Array2 := naive_C_Rules64.UInt128Array2
private noncomputable abbrev uint128Array3 := naive_C_Rules64.UInt128Array3
private noncomputable abbrev floatArray := naive_C_Rules64.FloatArray
private noncomputable abbrev floatArray2 := naive_C_Rules64.FloatArray2
private noncomputable abbrev floatArray3 := naive_C_Rules64.FloatArray3
private noncomputable abbrev doubleArray := naive_C_Rules64.DoubleArray
private noncomputable abbrev doubleArray2 := naive_C_Rules64.DoubleArray2
private noncomputable abbrev doubleArray3 := naive_C_Rules64.DoubleArray3
private noncomputable abbrev longDoubleArray := naive_C_Rules64.LongDoubleArray
private noncomputable abbrev longDoubleArray2 := naive_C_Rules64.LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := naive_C_Rules64.LongDoubleArray3
private noncomputable abbrev ptrArray := naive_C_Rules64.PtrArray
private noncomputable abbrev ptrArray2 := naive_C_Rules64.PtrArray2
private noncomputable abbrev ptrArray3 := naive_C_Rules64.PtrArray3
private noncomputable abbrev ptrPtrArray2 := naive_C_Rules64.PtrPtrArray2
private noncomputable abbrev store_string := naive_C_Rules64.store_string

private noncomputable abbrev store_stringLit := naive_C_Rules64.store_stringLit

noncomputable def Specs.strstr.default [programVariables : CEnv] : naive_C_Rules64.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL hs : (List Int),
ALL ns : (List Int),
naive_C_Rules64.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((h, n) : Int × Int) =>
  (“ ((0 : Int) <= ((@Zlength Int) (hs))) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (ns))) ” &&
  “ ( SimpleC.stdlib.musl.strstr_rel_lib.nonzero_bytes  hs) ” &&
  “ ( SimpleC.stdlib.musl.strstr_rel_lib.nonzero_bytes  ns) ”
  &&  (ucharArray.full h (((@Zlength Int) (hs)) + 1) (hs ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full n (((@Zlength Int) (ns)) + 1) (ns ++ ((0 : Int) :: (@List.nil Int))))))
(fun ((h, n) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.musl.strstr_rel_lib.strstr_result  hs ns h retval) ”
  &&  (ucharArray.full h (((@Zlength Int) (hs)) + 1) (hs ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full n (((@Zlength Int) (ns)) + 1) (ns ++ ((0 : Int) :: (@List.nil Int)))))) F)

noncomputable def FnPtrSpec.strstr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules64.func_ptr_spec ( &( "strstr" ) ) (Specs.strstr.default (programVariables := programVariables))

noncomputable def Specs.twoway_strstr.default [programVariables : CEnv] : naive_C_Rules64.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL hs : (List Int),
ALL ns : (List Int),
naive_C_Rules64.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((h, n) : Int × Int) =>
  (“ ( SimpleC.stdlib.musl.strstr_rel_lib.nonzero_bytes  hs) ” &&
  “ ( SimpleC.stdlib.musl.strstr_rel_lib.nonzero_bytes  ns) ” &&
  “ (5 <= ((@Zlength Int) (ns))) ” &&
  “ (4 <= ((@Zlength Int) (hs))) ” &&
  “ (((@Zlength Int) (ns)) <= 18446744073709551615) ” &&
  “ (((@Zlength Int) (hs)) <= 18446744073709551615) ”
  &&  (ucharArray.full h (((@Zlength Int) (hs)) + 1) (hs ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full n (((@Zlength Int) (ns)) + 1) (ns ++ ((0 : Int) :: (@List.nil Int))))))
(fun ((h, n) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.musl.strstr_rel_lib.strstr_result  hs ns h retval) ”
  &&  (ucharArray.full h (((@Zlength Int) (hs)) + 1) (hs ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full n (((@Zlength Int) (ns)) + 1) (ns ++ ((0 : Int) :: (@List.nil Int)))))) F)

noncomputable def FnPtrSpec.twoway_strstr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules64.func_ptr_spec ( &( "twoway_strstr" ) ) (Specs.twoway_strstr.default (programVariables := programVariables))

noncomputable def Specs.fourbyte_strstr.default [programVariables : CEnv] : naive_C_Rules64.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL hs : (List Int),
ALL ns : (List Int),
naive_C_Rules64.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((h, n) : Int × Int) =>
  (“ ( SimpleC.stdlib.musl.strstr_rel_lib.nonzero_bytes  hs) ” &&
  “ ( SimpleC.stdlib.musl.strstr_rel_lib.nonzero_bytes  ns) ” &&
  “ (((@Zlength Int) (ns)) = 4) ” &&
  “ (4 <= ((@Zlength Int) (hs))) ”
  &&  (ucharArray.full h (((@Zlength Int) (hs)) + 1) (hs ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full n (((@Zlength Int) (ns)) + 1) (ns ++ ((0 : Int) :: (@List.nil Int))))))
(fun ((h, n) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.musl.strstr_rel_lib.strstr_result  hs ns h retval) ”
  &&  (ucharArray.full h (((@Zlength Int) (hs)) + 1) (hs ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full n (((@Zlength Int) (ns)) + 1) (ns ++ ((0 : Int) :: (@List.nil Int)))))) F)

noncomputable def FnPtrSpec.fourbyte_strstr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules64.func_ptr_spec ( &( "fourbyte_strstr" ) ) (Specs.fourbyte_strstr.default (programVariables := programVariables))

noncomputable def Specs.threebyte_strstr.default [programVariables : CEnv] : naive_C_Rules64.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL hs : (List Int),
ALL ns : (List Int),
naive_C_Rules64.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((h, n) : Int × Int) =>
  (“ ( SimpleC.stdlib.musl.strstr_rel_lib.nonzero_bytes  hs) ” &&
  “ ( SimpleC.stdlib.musl.strstr_rel_lib.nonzero_bytes  ns) ” &&
  “ (((@Zlength Int) (ns)) = 3) ” &&
  “ (3 <= ((@Zlength Int) (hs))) ”
  &&  (ucharArray.full h (((@Zlength Int) (hs)) + 1) (hs ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full n (((@Zlength Int) (ns)) + 1) (ns ++ ((0 : Int) :: (@List.nil Int))))))
(fun ((h, n) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.musl.strstr_rel_lib.strstr_result  hs ns h retval) ”
  &&  (ucharArray.full h (((@Zlength Int) (hs)) + 1) (hs ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full n (((@Zlength Int) (ns)) + 1) (ns ++ ((0 : Int) :: (@List.nil Int)))))) F)

noncomputable def FnPtrSpec.threebyte_strstr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules64.func_ptr_spec ( &( "threebyte_strstr" ) ) (Specs.threebyte_strstr.default (programVariables := programVariables))

noncomputable def Specs.twobyte_strstr.default [programVariables : CEnv] : naive_C_Rules64.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL hs : (List Int),
ALL ns : (List Int),
naive_C_Rules64.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((h, n) : Int × Int) =>
  (“ ( SimpleC.stdlib.musl.strstr_rel_lib.nonzero_bytes  hs) ” &&
  “ ( SimpleC.stdlib.musl.strstr_rel_lib.nonzero_bytes  ns) ” &&
  “ (((@Zlength Int) (ns)) = 2) ” &&
  “ (2 <= ((@Zlength Int) (hs))) ”
  &&  (ucharArray.full h (((@Zlength Int) (hs)) + 1) (hs ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full n (((@Zlength Int) (ns)) + 1) (ns ++ ((0 : Int) :: (@List.nil Int))))))
(fun ((h, n) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.musl.strstr_rel_lib.strstr_result  hs ns h retval) ”
  &&  (ucharArray.full h (((@Zlength Int) (hs)) + 1) (hs ++ ((0 : Int) :: (@List.nil Int))))
  ** (ucharArray.full n (((@Zlength Int) (ns)) + 1) (ns ++ ((0 : Int) :: (@List.nil Int)))))) F)

noncomputable def FnPtrSpec.twobyte_strstr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules64.func_ptr_spec ( &( "twobyte_strstr" ) ) (Specs.twobyte_strstr.default (programVariables := programVariables))

noncomputable def Specs.memchr.default [programVariables : CEnv] : naive_C_Rules64.Spec ([(CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Unsigned I64))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL suffix : (List Int),
naive_C_Rules64.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Unsigned I64))], (CT_pointer (CT_basic CT_void)))
(fun ((s, (c, count)) : Int × Int × Int) =>
  (“ (c = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.musl.strstr_rel_lib.nonzero_bytes  suffix) ”
  &&  (ucharArray.full s (((@Zlength Int) (suffix)) + 1) (suffix ++ ((0 : Int) :: (@List.nil Int))))))
(fun ((s, (c, count)) : Int × Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.musl.strstr_rel_lib.memchr_zero_result  suffix s (0 : Int) count retval) ”
  &&  (ucharArray.full s (((@Zlength Int) (suffix)) + 1) (suffix ++ ((0 : Int) :: (@List.nil Int)))))) F)

noncomputable def FnPtrSpec.memchr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules64.func_ptr_spec ( &( "memchr" ) ) (Specs.memchr.default (programVariables := programVariables))

noncomputable def Specs.memcmp.default [programVariables : CEnv] : naive_C_Rules64.Spec ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL bytes : (List Int),
naive_C_Rules64.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Signed I32)))
(fun ((a, (b, count)) : Int × Int × Int) =>
  (EX off : Int,
  “ (b = (a + (off * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= off) ” &&
  “ ((off + count) <= (((@Zlength Int) (bytes)) + 1)) ”
  &&  (ucharArray.full a (((@Zlength Int) (bytes)) + 1) (bytes ++ ((0 : Int) :: (@List.nil Int))))))
(fun ((a, (b, count)) : Int × Int × Int) (retval : Int) =>
  (EX off_2 : Int,
  “ (b = (a + (off_2 * sizeof(UCHAR)))) ” &&
  “ ((0 : Int) <= off_2) ” &&
  “ ((off_2 + count) <= (((@Zlength Int) (bytes)) + 1)) ” &&
  “ ( SimpleC.stdlib.musl.strstr_rel_lib.memcmp_zero  (bytes ++ ((0 : Int) :: (@List.nil Int))) (0 : Int) off_2 count retval) ”
  &&  (ucharArray.full a (((@Zlength Int) (bytes)) + 1) (bytes ++ ((0 : Int) :: (@List.nil Int)))))) F)

noncomputable def FnPtrSpec.memcmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules64.func_ptr_spec ( &( "memcmp" ) ) (Specs.memcmp.default (programVariables := programVariables))

noncomputable def Specs.strchr.default [programVariables : CEnv] : naive_C_Rules64.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL hs : (List Int),
naive_C_Rules64.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8))))
(fun ((s, c) : Int × Int) =>
  (“ ( SimpleC.stdlib.musl.strstr_rel_lib.nonzero_bytes  hs) ” &&
  “ ((0 : Int) < c) ” &&
  “ (c < 256) ”
  &&  (ucharArray.full s (((@Zlength Int) (hs)) + 1) (hs ++ ((0 : Int) :: (@List.nil Int))))))
(fun ((s, c) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.musl.strstr_rel_lib.strchr_result  hs c s retval) ”
  &&  (ucharArray.full s (((@Zlength Int) (hs)) + 1) (hs ++ ((0 : Int) :: (@List.nil Int)))))) F)

noncomputable def FnPtrSpec.strchr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.musl.strstr_RL_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules64.func_ptr_spec ( &( "strchr" ) ) (Specs.strchr.default (programVariables := programVariables))

end SimpleC.stdlib.musl.strstr_RL_c_program_spec
