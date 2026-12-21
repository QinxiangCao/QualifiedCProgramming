import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec
import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_lib
import SimpleC.stdlib.string_lib
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P062_1729F_kirei_and_the_linear_function_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL __default : ((Int × Int) × Int),
ALL __default_2 : (Int × Int),
ALL text : (List Int),
ALL qs : (List ((Int × Int) × Int)),
ALL ql_data : (List Int),
ALL qr_data : (List Int),
ALL qk_data : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((s, (w, (m, (ql, (qr, (qk, (out1, out2))))))) : Int × Int × Int × Int × Int × Int × Int × Int) =>
  (“ (2 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= w) ” &&
  “ (w < ((@Zlength Int) (text))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ” &&
  “ (m = ((@Zlength ((Int × Int) × Int)) (qs))) ” &&
  “ (((@Zlength Int) (ql_data)) = m) ” &&
  “ (((@Zlength Int) (qr_data)) = m) ” &&
  “ (((@Zlength Int) (qk_data)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((((((Znth i ql_data (0 : Int)) = (ztriple_1 ((Znth i qs __default)))) ∧ ((Znth i qr_data (0 : Int)) = (ztriple_2 ((Znth i qs __default))))) ∧ ((Znth i qk_data (0 : Int)) = (ztriple_3 ((Znth i qs __default))))) ∧ (1 <= (Znth i ql_data (0 : Int)))) ∧ ((Znth i ql_data (0 : Int)) <= (Znth i qr_data (0 : Int)))) ∧ ((Znth i qr_data (0 : Int)) <= ((@Zlength Int) (text)))) ∧ ((0 : Int) <= (Znth i qk_data (0 : Int)))) ∧ ((Znth i qk_data (0 : Int)) < 9))) ”
  &&  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full ql m ql_data)
  ** (intArray.full qr m qr_data)
  ** (intArray.full qk m qk_data)
  ** (intArray.undef_full out1 m)
  ** (intArray.undef_full out2 m)))
(fun ((s, (w, (m, (ql, (qr, (qk, (out1, out2))))))) : Int × Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX out : (List (Int × Int)), EX out1_data : (List Int), EX out2_data : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_lib.Spec  w text qs out) ” &&
  “ (((@Zlength (Int × Int)) (out)) = m) ” &&
  “ (((@Zlength Int) (out1_data)) = m) ” &&
  “ (((@Zlength Int) (out2_data)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i out1_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i out __default_2)))) ∧ ((Znth i out2_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i out __default_2)))))) ”
  &&  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full ql m ql_data)
  ** (intArray.full qr m qr_data)
  ** (intArray.full qk m qk_data)
  ** (intArray.full out1 m out1_data)
  ** (intArray.full out2 m out2_data))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.free.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void))
(fun (ptr : Int) =>
  (EX values : (List Int), EX cap : Int,
  (intArray.full ptr cap values)))
(fun (ptr : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free" ) ) (Specs.free.default (programVariables := programVariables))

noncomputable def Specs.calloc.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I32)), (CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I32)), (CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun ((nmemb, size) : Int × Int) =>
  (“ ((0 : Int) <= nmemb) ” &&
  “ (size = sizeof(INT)) ”
  &&  emp))
(fun ((nmemb, size) : Int × Int) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ”
  &&  (intArray.full retval nmemb ((@repeat_Z Int) ((0 : Int)) (nmemb))))) F)

noncomputable def FnPtrSpec.calloc.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "calloc" ) ) (Specs.calloc.default (programVariables := programVariables))

noncomputable def Specs.strncat.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strncat.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strncat.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strncat" ) ) (Specs.strncat.default (programVariables := programVariables))

noncomputable def Specs.strcat.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strcat.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strcat.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strcat" ) ) (Specs.strcat.default (programVariables := programVariables))

noncomputable def Specs.strncpy.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strncpy.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strncpy.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strncpy" ) ) (Specs.strncpy.default (programVariables := programVariables))

noncomputable def Specs.strcpy.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strcpy.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strcpy.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strcpy" ) ) (Specs.strcpy.default (programVariables := programVariables))

noncomputable def Specs.strncmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strncmp.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strncmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strncmp" ) ) (Specs.strncmp.default (programVariables := programVariables))

noncomputable def Specs.strcmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Signed I32))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strcmp.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strcmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strcmp" ) ) (Specs.strcmp.default (programVariables := programVariables))

noncomputable def Specs.strchr.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strchr.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strchr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strchr" ) ) (Specs.strchr.default (programVariables := programVariables))

noncomputable def Specs.memchr.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memchr.default (programVariables := programVariables)

noncomputable def FnPtrSpec.memchr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memchr" ) ) (Specs.memchr.default (programVariables := programVariables))

noncomputable def Specs.memset.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memset.default (programVariables := programVariables)

noncomputable def FnPtrSpec.memset.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memset" ) ) (Specs.memset.default (programVariables := programVariables))

noncomputable def Specs.memmove.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memmove.default (programVariables := programVariables)

noncomputable def FnPtrSpec.memmove.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memmove" ) ) (Specs.memmove.default (programVariables := programVariables))

noncomputable def Specs.memcpy.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memcpy.default (programVariables := programVariables)

noncomputable def FnPtrSpec.memcpy.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memcpy" ) ) (Specs.memcpy.default (programVariables := programVariables))

noncomputable def Specs.strlen.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Signed I32))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strlen.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strlen.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strlen" ) ) (Specs.strlen.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P062_1729F_kirei_and_the_linear_function_c_program_spec
