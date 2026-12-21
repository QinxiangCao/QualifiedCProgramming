import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P046_1082C_multi_subject_competition_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_unnamed 0) 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL __default : (Int × Int),
ALL students : (List (Int × Int)),
ALL raw : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_unnamed 0) 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I64)))
(fun ((a, (n, m)) : Int × Int × Int) =>
  (“ (1 <= ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength (Int × Int)) (students)) <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000)))) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default)))))) ”
  &&  (intArray.full a (2 * n) raw)))
(fun ((a, (n, m)) : Int × Int × Int) (retval : Int) =>
  (EX students_after : (List (Int × Int)), EX raw_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib.Spec  m students retval) ” &&
  “ (Permutation students students_after) ” &&
  “ (((@Zlength Int) (raw_after)) = (2 * n)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw_after (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students_after __default)))) ∧ ((Znth ((2 * i) + 1) raw_after (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students_after __default)))))) ”
  &&  (intArray.full a (2 * n) raw_after))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.free.free_int64 [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void))
(fun (ptr : Int) =>
  (EX values : (List Int), EX cap : Int,
  (int64Array.full ptr cap values)))
(fun (ptr : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free.free_int64 [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free" ) ) (Specs.free.free_int64 (programVariables := programVariables))

noncomputable def Specs.qsort.qsort_candidates [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_unnamed 0) 0)), (CT_basic (CT_int Unsigned I32)), (CT_basic (CT_int Unsigned I32)), (CT_pointer (CT_function (CT_basic (CT_int Signed I32)) [(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))]))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL __default : (Int × Int),
ALL contents : (List (Int × Int)),
ALL raw_contents : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_unnamed 0) 0)), (CT_basic (CT_int Unsigned I32)), (CT_basic (CT_int Unsigned I32)), (CT_pointer (CT_function (CT_basic (CT_int Signed I32)) [(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))]))], (CT_basic CT_void))
(fun ((base, (nmemb, (size, compar))) : Int × Int × Int × Int) =>
  (“ (nmemb = ((@Zlength (Int × Int)) (contents))) ” &&
  “ (((@Zlength Int) (raw_contents)) = (2 * nmemb)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < nmemb)) -> (((Znth (2 * i) raw_contents (0 : Int)) = ((@Prod.fst Int Int) ((Znth i contents __default)))) ∧ ((Znth ((2 * i) + 1) raw_contents (0 : Int)) = ((@Prod.snd Int Int) ((Znth i contents __default)))))) ”
  &&  (intArray.full base (2 * nmemb) raw_contents)))
(fun ((base, (nmemb, (size, compar))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX sorted : (List (Int × Int)), EX raw_sorted : (List Int),
  “ (Permutation contents sorted) ” &&
  “ (CandidatesSorted sorted) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = nmemb) ” &&
  “ (((@Zlength Int) (raw_sorted)) = (2 * nmemb)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < nmemb)) -> (((Znth (2 * i) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth i sorted __default)))) ∧ ((Znth ((2 * i) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth i sorted __default)))))) ”
  &&  (intArray.full base (2 * nmemb) raw_sorted))) F)

noncomputable def FnPtrSpec.qsort.qsort_candidates [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "qsort" ) ) (Specs.qsort.qsort_candidates (programVariables := programVariables))

noncomputable def Specs.calloc.calloc_int64 [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I32)), (CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I32)), (CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun ((nmemb, size) : Int × Int) =>
  (“ ((0 : Int) <= cap) ” &&
  “ (nmemb = cap) ” &&
  “ (size = sizeof(INT64)) ”
  &&  emp))
(fun ((nmemb, size) : Int × Int) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ”
  &&  (int64Array.full retval cap ((@repeat_Z Int) ((0 : Int)) (cap))))) F)

noncomputable def FnPtrSpec.calloc.calloc_int64 [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "calloc" ) ) (Specs.calloc.calloc_int64 (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_c_program_spec
