import SimpleC.SL.LeanPrinterPrelude
import SimpleC.stdlib.glibc.strlen_word_c_program
import SimpleC.stdlib.glibc.strlen_word_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.strlen_word_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.glibc.strlen_word_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv va vt).cenv_ptr_size = 8 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance strlen_word_c_program_specSacContext : SacContext := ⟨Snaive_C_Rules64⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch64⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.LittleEndian⟩
private abbrev generatedRules : AggregateRules :=
  { toSeparationLogicSig := SacContext.rules,
    Arch := SacContext.arch, Endian := SacContext.endian }

private noncomputable abbrev generatedStoreString := generatedRules.store_string
private noncomputable abbrev generatedStoreStringLit := generatedRules.store_stringLit
private noncomputable abbrev charArray := Snaive_C_Rules64.CharArray
private noncomputable abbrev charArray2 := Snaive_C_Rules64.CharArray2
private noncomputable abbrev charArray3 := Snaive_C_Rules64.CharArray3
private noncomputable abbrev charPtrArray2 := Snaive_C_Rules64.CharPtrArray2
private noncomputable abbrev ucharArray := Snaive_C_Rules64.UCharArray
private noncomputable abbrev ucharArray2 := Snaive_C_Rules64.UCharArray2
private noncomputable abbrev ucharArray3 := Snaive_C_Rules64.UCharArray3
private noncomputable abbrev ucharPtrArray2 := Snaive_C_Rules64.UCharPtrArray2
private noncomputable abbrev shortArray := Snaive_C_Rules64.ShortArray
private noncomputable abbrev shortArray2 := Snaive_C_Rules64.ShortArray2
private noncomputable abbrev shortArray3 := Snaive_C_Rules64.ShortArray3
private noncomputable abbrev shortPtrArray2 := Snaive_C_Rules64.ShortPtrArray2
private noncomputable abbrev ushortArray := Snaive_C_Rules64.UShortArray
private noncomputable abbrev ushortArray2 := Snaive_C_Rules64.UShortArray2
private noncomputable abbrev ushortArray3 := Snaive_C_Rules64.UShortArray3
private noncomputable abbrev ushortPtrArray2 := Snaive_C_Rules64.UShortPtrArray2
private noncomputable abbrev intArray := Snaive_C_Rules64.IntArray
private noncomputable abbrev intArray2 := Snaive_C_Rules64.IntArray2
private noncomputable abbrev intArray3 := Snaive_C_Rules64.IntArray3
private noncomputable abbrev intPtrArray2 := Snaive_C_Rules64.IntPtrArray2
private noncomputable abbrev uintArray := Snaive_C_Rules64.UIntArray
private noncomputable abbrev uintArray2 := Snaive_C_Rules64.UIntArray2
private noncomputable abbrev uintArray3 := Snaive_C_Rules64.UIntArray3
private noncomputable abbrev uintPtrArray2 := Snaive_C_Rules64.UIntPtrArray2
private noncomputable abbrev int64Array := Snaive_C_Rules64.Int64Array
private noncomputable abbrev int64Array2 := Snaive_C_Rules64.Int64Array2
private noncomputable abbrev int64Array3 := Snaive_C_Rules64.Int64Array3
private noncomputable abbrev int64PtrArray2 := Snaive_C_Rules64.Int64PtrArray2
private noncomputable abbrev uint64Array := Snaive_C_Rules64.UInt64Array
private noncomputable abbrev uint64Array2 := Snaive_C_Rules64.UInt64Array2
private noncomputable abbrev uint64Array3 := Snaive_C_Rules64.UInt64Array3
private noncomputable abbrev uint64PtrArray2 := Snaive_C_Rules64.UInt64PtrArray2
private noncomputable abbrev boolArray := Snaive_C_Rules64.BoolArray
private noncomputable abbrev boolArray2 := Snaive_C_Rules64.BoolArray2
private noncomputable abbrev boolArray3 := Snaive_C_Rules64.BoolArray3
private noncomputable abbrev int128Array := Snaive_C_Rules64.Int128Array
private noncomputable abbrev int128Array2 := Snaive_C_Rules64.Int128Array2
private noncomputable abbrev int128Array3 := Snaive_C_Rules64.Int128Array3
private noncomputable abbrev uint128Array := Snaive_C_Rules64.UInt128Array
private noncomputable abbrev uint128Array2 := Snaive_C_Rules64.UInt128Array2
private noncomputable abbrev uint128Array3 := Snaive_C_Rules64.UInt128Array3
private noncomputable abbrev floatArray := Snaive_C_Rules64.FloatArray
private noncomputable abbrev floatArray2 := Snaive_C_Rules64.FloatArray2
private noncomputable abbrev floatArray3 := Snaive_C_Rules64.FloatArray3
private noncomputable abbrev doubleArray := Snaive_C_Rules64.DoubleArray
private noncomputable abbrev doubleArray2 := Snaive_C_Rules64.DoubleArray2
private noncomputable abbrev doubleArray3 := Snaive_C_Rules64.DoubleArray3
private noncomputable abbrev longDoubleArray := Snaive_C_Rules64.LongDoubleArray
private noncomputable abbrev longDoubleArray2 := Snaive_C_Rules64.LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := Snaive_C_Rules64.LongDoubleArray3
private noncomputable abbrev ptrArray := Snaive_C_Rules64.PtrArray
private noncomputable abbrev ptrArray2 := Snaive_C_Rules64.PtrArray2
private noncomputable abbrev ptrArray3 := Snaive_C_Rules64.PtrArray3
private noncomputable abbrev ptrPtrArray2 := Snaive_C_Rules64.PtrPtrArray2
private noncomputable abbrev store_string := Snaive_C_Rules64.store_string

private noncomputable abbrev store_stringLit := Snaive_C_Rules64.store_stringLit

noncomputable def Specs.strlen_word.capacity_spec [programVariables : CEnv] : Snaive_C_Rules64.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_basic (CT_int Unsigned I64))) :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL capacity : Int,
ALL m : (List Int),
Snaive_C_Rules64.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_basic (CT_int Unsigned I64)))
(fun (s : Int) =>
  (“ ((0 : Int) <= s) ” &&
  “ ((Z.rem s 8) = (0 : Int)) ” &&
  “ ((s + (capacity * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= capacity) ”
  &&  ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string  s capacity m)))
(fun (s : Int) (retval : Int) =>
  (“ (retval = ((@Zlength Int) (m))) ”
  &&  ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string  s capacity m))) F)

noncomputable def FnPtrSpec.strlen_word.capacity_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  Snaive_C_Rules64.func_ptr_spec ( &( "strlen_word" ) ) (Specs.strlen_word.capacity_spec (programVariables := programVariables))

noncomputable def Specs.strlen_word.exact_spec [programVariables : CEnv] : Snaive_C_Rules64.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_basic (CT_int Unsigned I64))) :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL m : (List Int),
Snaive_C_Rules64.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8)))], (CT_basic (CT_int Unsigned I64)))
(fun (s : Int) =>
  (“ ((0 : Int) <= s) ” &&
  “ ((Z.rem s 8) = (0 : Int)) ” &&
  “ ((s + ((((@Zlength Int) (m)) + 1) * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((8 * ((Z.quot ((@Zlength Int) (m)) 8) + 1)) <= (((@Zlength Int) (m)) + 1)) ”
  &&  ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string_exact  s m)))
(fun (s : Int) (retval : Int) =>
  (“ (retval = ((@Zlength Int) (m))) ”
  &&  ( SimpleC.stdlib.glibc.strlen_word_lib.ObjectString.store_string_exact  s m))) F)

noncomputable def FnPtrSpec.strlen_word.exact_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  Snaive_C_Rules64.func_ptr_spec ( &( "strlen_word" ) ) (Specs.strlen_word.exact_spec (programVariables := programVariables))

noncomputable def Specs.sl_first_zero.default [programVariables : CEnv] : Snaive_C_Rules64.Spec ([(CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64))) :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
Snaive_C_Rules64.HoareFun ([(CT_basic (CT_int Unsigned I64)), (CT_basic (CT_int Unsigned I64))], (CT_basic (CT_int Unsigned I64)))
(fun ((w, start) : Int × Int) =>
  (“ ((0 : Int) <= start) ” &&
  “ (start < 8) ” &&
  “ ((0 : Int) <= w) ” &&
  “ (w <= 18446744073709551615) ”
  &&  emp))
(fun ((w, start) : Int × Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.glibc.strlen_word_lib.sl_found  w start retval) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.sl_first_zero.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  Snaive_C_Rules64.func_ptr_spec ( &( "sl_first_zero" ) ) (Specs.sl_first_zero.default (programVariables := programVariables))

noncomputable def Specs.sl_load_word.default [programVariables : CEnv] : Snaive_C_Rules64.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I64)))], (CT_basic (CT_int Unsigned I64))) :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL s : Int,
ALL capacity : Int,
ALL bytes : (List Int),
Snaive_C_Rules64.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I64)))], (CT_basic (CT_int Unsigned I64)))
(fun (p : Int) =>
  (“ ((0 : Int) <= s) ” &&
  “ (s <= ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p))) ” &&
  “ ((( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) + 8) <= (s + capacity)) ” &&
  “ ((s + capacity) <= 18446744073709551615) ” &&
  “ ((Z.rem ( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) 8) = (0 : Int)) ”
  &&  (ucharArray.full s capacity bytes)))
(fun (p : Int) (retval : Int) =>
  (“ ( SimpleC.stdlib.glibc.strlen_word_lib.sl_word_matches  retval bytes (( SimpleC.stdlib.glibc.strlen_word_lib.sl_addr  (p)) - s)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 18446744073709551615) ”
  &&  (ucharArray.full s capacity bytes))) F)

noncomputable def FnPtrSpec.sl_load_word.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.strlen_word_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  Snaive_C_Rules64.func_ptr_spec ( &( "sl_load_word" ) ) (Specs.sl_load_word.default (programVariables := programVariables))

end SimpleC.stdlib.glibc.strlen_word_c_program_spec
