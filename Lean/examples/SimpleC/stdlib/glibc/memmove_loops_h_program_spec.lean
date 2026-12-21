import SimpleC.SL.LeanPrinterPrelude
import SimpleC.stdlib.glibc.memmove_loops_h_program
import SimpleC.stdlib.glibc.memmove_lib
import SimpleC.stdlib.glibc.memmove_model
import SimpleC.stdlib.glibc.memmove_contract_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.memmove_loops_h_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.stdlib.glibc.memmove_loops_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.stdlib.glibc.memmove_loops_h_program.ProgramCEnv va vt).cenv_ptr_size = 8 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance memmove_loops_h_program_specSacContext : SacContext := ⟨Snaive_C_Rules64⟩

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

noncomputable def Specs.mm_copy_backward.default [programVariables : CEnv] : Snaive_C_Rules64.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL b1 : Int,
ALL n1 : Int,
ALL b2 : Int,
ALL n2 : Int,
ALL m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ,
Snaive_C_Rules64.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64))], (CT_basic CT_void))
(fun ((dest, (src, n)) : Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (src <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))))
(fun ((dest, (src, n)) : Int × Int × Int) (_ : Unit) =>
  ((ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n))))))) F)

noncomputable def FnPtrSpec.mm_copy_backward.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  Snaive_C_Rules64.func_ptr_spec ( &( "mm_copy_backward" ) ) (Specs.mm_copy_backward.default (programVariables := programVariables))

noncomputable def Specs.mm_copy_forward.default [programVariables : CEnv] : Snaive_C_Rules64.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL b1 : Int,
ALL n1 : Int,
ALL b2 : Int,
ALL n2 : Int,
ALL m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ,
Snaive_C_Rules64.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64))], (CT_basic CT_void))
(fun ((dest, (src, n)) : Int × Int × Int) =>
  ((“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (dest <= src) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))))
  ||
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))))))
(fun ((dest, (src, n)) : Int × Int × Int) (_ : Unit) =>
  ((ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n))))))) F)

noncomputable def FnPtrSpec.mm_copy_forward.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  Snaive_C_Rules64.func_ptr_spec ( &( "mm_copy_forward" ) ) (Specs.mm_copy_forward.default (programVariables := programVariables))

noncomputable def Specs.mm_copy_forward.direction_spec [programVariables : CEnv] : Snaive_C_Rules64.Spec ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL b1 : Int,
ALL n1 : Int,
ALL b2 : Int,
ALL n2 : Int,
ALL m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ,
Snaive_C_Rules64.HoareFun ([(CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_pointer (CT_basic (CT_int Unsigned I8))), (CT_basic (CT_int Unsigned I64))], (CT_basic CT_void))
(fun ((dest, (src, n)) : Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_contract_lib.mm_forward_ok  src dest n) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m)))))
(fun ((dest, (src, n)) : Int × Int × Int) (_ : Unit) =>
  ((ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n))))))) F)

noncomputable def FnPtrSpec.mm_copy_forward.direction_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.stdlib.glibc.memmove_loops_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  Snaive_C_Rules64.func_ptr_spec ( &( "mm_copy_forward" ) ) (Specs.mm_copy_forward.direction_spec (programVariables := programVariables))

namespace Specs
noncomputable def mm_copy_forward_default_entail_direction_spec [programVariables : CEnv] : Prop :=
forall (b1 : Int) (n1 : Int) (b2 : Int) (n2 : Int) (m :  SimpleC.stdlib.glibc.memmove_model.mm_memory ) (dest : Int) (src : Int) (n : Int) ,
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1) ” &&
  “ ((0 : Int) <= n2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_contract_lib.mm_forward_ok  src dest n) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1 n1 b2 n2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m src dest n b1 n1 b2 n2) ”
  &&  (ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (m)))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (m))))
|--
  EX b1_2 : Int,
  EX n1_2 : Int,
  EX b2_2 : Int,
  EX n2_2 : Int,
  EX m_2 :  SimpleC.stdlib.glibc.memmove_model.mm_memory ,
  ((“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1_2) ” &&
  “ ((0 : Int) <= n2_2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ (dest <= src) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1_2 n1_2 b2_2 n2_2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m_2 src dest n b1_2 n1_2 b2_2 n2_2) ”
  &&  (ucharArray.mixed_full b1_2 n1_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1_2) (n1_2) (m_2)))
  ** (ucharArray.mixed_full b2_2 n2_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2_2) (n2_2) (m_2))))
  ||
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n1_2) ” &&
  “ ((0 : Int) <= n2_2) ” &&
  “ ((0 : Int) <= src) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= dest) ” &&
  “ ((dest + (n * sizeof(UCHAR))) <= 18446744073709551615) ” &&
  “ ((src + (n * sizeof(UCHAR))) <= dest) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_separated  b1_2 n1_2 b2_2 n2_2) ” &&
  “ ( SimpleC.stdlib.glibc.memmove_lib.mm_access  m_2 src dest n b1_2 n1_2 b2_2 n2_2) ”
  &&  (ucharArray.mixed_full b1_2 n1_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1_2) (n1_2) (m_2)))
  ** (ucharArray.mixed_full b2_2 n2_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2_2) (n2_2) (m_2)))))
  **
  (  ((ucharArray.mixed_full b1_2 n1_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1_2) (n1_2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m_2) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2_2 n2_2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2_2) (n2_2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m_2) (src) (dest) (n))))))
  -*
  ((ucharArray.mixed_full b1 n1 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b1) (n1) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))
  ** (ucharArray.mixed_full b2 n2 ( SimpleC.stdlib.glibc.memmove_lib.mm_cells  (b2) (n2) (( SimpleC.stdlib.glibc.memmove_model.mm_snapshot  (m) (src) (dest) (n)))))))

structure Spec_Correct [programVariables : CEnv] : Prop where
  proof_of_mm_copy_forward_default_entail_direction_spec : mm_copy_forward_default_entail_direction_spec (programVariables := programVariables)
end Specs
end SimpleC.stdlib.glibc.memmove_loops_h_program_spec
