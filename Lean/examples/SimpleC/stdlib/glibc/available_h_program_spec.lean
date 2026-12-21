import SimpleC.SL.LeanPrinterPrelude
import SimpleC.stdlib.glibc.available_h_program
import SimpleC.stdlib.glibc.two_way_dynamic_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.available_h_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.glibc.available_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.stdlib.glibc.available_h_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance available_h_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.available.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I64))), (CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.stdlib.glibc.available_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL bytes : (List Int),
ALL total : Int,
ALL known : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I64))), (CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Signed I32)))
(fun ((h, (h_l, (j, n_l))) : Int × Int × Int × Int) =>
  (“ ((0 : Int) <= known) ” &&
  “ (known <= total) ” &&
  “ (total <= INT_MAX) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= known) ” &&
  “ ((0 : Int) < n_l) ” &&
  “ (n_l <= INT_MAX) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes) ”
  &&  ((h_l) # UInt64 |-> (known))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)))
(fun ((h, (h_l, (j, n_l))) : Int × Int × Int × Int) (retval : Int) =>
  ((EX next : Int,
  “ (known <= next) ” &&
  “ (next <= total) ” &&
  “ (retval = 1) ” &&
  “ ((j + n_l) <= next) ”
  &&  ((h_l) # UInt64 |-> (next))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total))
  ||
  (EX next_2 : Int,
  “ (known <= next_2) ” &&
  “ (next_2 <= total) ” &&
  “ (retval = (0 : Int)) ” &&
  “ (next_2 = total) ” &&
  “ (total < (j + n_l)) ”
  &&  ((h_l) # UInt64 |-> (next_2))
  ** (ucharArray.full h total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  h total)))) F)

noncomputable def FnPtrSpec.available.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.available_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "available" ) ) (Specs.available.default (programVariables := programVariables))

noncomputable def Specs.__strnlen.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64))) :=
  letI : CEnv := SimpleC.stdlib.glibc.available_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL base : Int,
ALL bytes : (List Int),
ALL total : Int,
ALL offset : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64)))
(fun ((s, limit) : Int × Int) =>
  (“ (s = (base + offset)) ” &&
  “ ((0 : Int) <= offset) ” &&
  “ (offset <= total) ” &&
  “ (total <= INT_MAX) ” &&
  “ ((0 : Int) <= limit) ” &&
  “ (limit <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_nonzero_bytes  bytes) ”
  &&  (ucharArray.full base total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  base total)))
(fun ((s, limit) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_probe_result  total offset limit retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= limit) ” &&
  “ ((offset + retval) <= total) ” &&
  “ ((retval < limit) -> ((offset + retval) = total)) ”
  &&  (ucharArray.full base total bytes)
  ** ( SimpleC.stdlib.glibc.two_way_dynamic_lib.tw_terminator  base total))) F)

noncomputable def FnPtrSpec.__strnlen.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.available_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "__strnlen" ) ) (Specs.__strnlen.default (programVariables := programVariables))

namespace Specs
end Specs
end SimpleC.stdlib.glibc.available_h_program_spec
