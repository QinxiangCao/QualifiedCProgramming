import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec
import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P070_886D_restoration_of_string_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_pointer (CT_basic (CT_int Signed I8)))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL g : (List (List Int)),
ALL rows : (List (List Int)),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_pointer (CT_basic (CT_int Signed I8)))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Signed I32)))
(fun ((n, (words, out)) : Int × Int × Int) =>
  (“ (Pre g) ” &&
  “ (1 <= ((@Zlength (List Int)) (g))) ” &&
  “ (((@Zlength (List Int)) (g)) <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) -> (((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) <= 100000))) ” &&
  “ forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (g)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) (((@Znth (List Int)) (i) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (g) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (g) ((@List.nil Int))))) < INT_MAX))) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)))
(fun ((n, (words, out)) : Int × Int × Int) (retval : Int) =>
  ((EX result : (List Int),
  “ (retval = 1) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g ((@Option.some (List Int)) (result))) ” &&
  “ (((@Zlength Int) (result)) < 64) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.full out (((@Zlength Int) (result)) + 1) (result ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg out (((@Zlength Int) (result)) + 1) 64))
  ||
  (EX written : Int, EX «partial» : (List Int),
  “ (retval = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= written) ” &&
  “ (written <= 26) ” &&
  “ (((@Zlength Int) («partial»)) = written) ”
  &&  (charPtrArray2.full words n rows)
  ** (charArray.full out written «partial»)
  ** (charArray.undef_seg out written 64)))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.strncat.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strncat.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strncat.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strncat" ) ) (Specs.strncat.default (programVariables := programVariables))

noncomputable def Specs.strcat.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strcat.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strcat.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strcat" ) ) (Specs.strcat.default (programVariables := programVariables))

noncomputable def Specs.strncpy.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strncpy.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strncpy.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strncpy" ) ) (Specs.strncpy.default (programVariables := programVariables))

noncomputable def Specs.strcpy.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strcpy.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strcpy.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strcpy" ) ) (Specs.strcpy.default (programVariables := programVariables))

noncomputable def Specs.strncmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strncmp.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strncmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strncmp" ) ) (Specs.strncmp.default (programVariables := programVariables))

noncomputable def Specs.strcmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Signed I32))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strcmp.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strcmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strcmp" ) ) (Specs.strcmp.default (programVariables := programVariables))

noncomputable def Specs.strchr.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strchr.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strchr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strchr" ) ) (Specs.strchr.default (programVariables := programVariables))

noncomputable def Specs.memchr.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memchr.default (programVariables := programVariables)

noncomputable def FnPtrSpec.memchr.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memchr" ) ) (Specs.memchr.default (programVariables := programVariables))

noncomputable def Specs.memset.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memset.default (programVariables := programVariables)

noncomputable def FnPtrSpec.memset.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memset" ) ) (Specs.memset.default (programVariables := programVariables))

noncomputable def Specs.memmove.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memmove.default (programVariables := programVariables)

noncomputable def FnPtrSpec.memmove.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memmove" ) ) (Specs.memmove.default (programVariables := programVariables))

noncomputable def Specs.memcpy.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I8)))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.memcpy.default (programVariables := programVariables)

noncomputable def FnPtrSpec.memcpy.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "memcpy" ) ) (Specs.memcpy.default (programVariables := programVariables))

noncomputable def Specs.strlen.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Signed I32))) :=
  SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program_spec.Specs.strlen.default (programVariables := programVariables)

noncomputable def FnPtrSpec.strlen.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strlen" ) ) (Specs.strlen.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program_spec
