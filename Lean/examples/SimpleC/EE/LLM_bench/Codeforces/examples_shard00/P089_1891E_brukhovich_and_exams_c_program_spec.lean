import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program
open CF00P089
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P089_1891E_brukhovich_and_exams_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL values : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic (CT_int Signed I32)))
(fun ((n, (k, a)) : Int × Int × Int) =>
  (“ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (int64Array.full a n values)))
(fun ((n, (k, a)) : Int × Int × Int) (retval : Int) =>
  (“ (Spec k values retval) ”
  &&  (int64Array.full a n values))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.free.free_int_prefix [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
ALL used : Int,
ALL contents : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void))], (CT_basic CT_void))
(fun (ptr : Int) =>
  (“ ((0 : Int) <= used) ” &&
  “ (used <= cap) ”
  &&  (intArray.seg ptr (0 : Int) used contents)
  ** (intArray.undef_seg ptr used cap)))
(fun (ptr : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free.free_int_prefix [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free" ) ) (Specs.free.free_int_prefix (programVariables := programVariables))

noncomputable def Specs.qsort.qsort_int_prefix [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Unsigned I32)), (CT_basic (CT_int Unsigned I32)), (CT_pointer (CT_function (CT_basic (CT_int Signed I32)) [(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))]))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL contents : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Unsigned I32)), (CT_basic (CT_int Unsigned I32)), (CT_pointer (CT_function (CT_basic (CT_int Signed I32)) [(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))]))], (CT_basic CT_void))
(fun ((base, (nmemb, (size, compar))) : Int × Int × Int × Int) =>
  (“ (nmemb = ((@Zlength Int) (contents))) ” &&
  “ (size = sizeof(INT)) ”
  &&  (intArray.seg base (0 : Int) nmemb contents)))
(fun ((base, (nmemb, (size, compar))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX sorted : (List Int),
  “ (Permutation contents sorted) ” &&
  “ (increasing sorted) ” &&
  “ (((@Zlength Int) (sorted)) = nmemb) ”
  &&  (intArray.seg base (0 : Int) nmemb sorted))) F)

noncomputable def FnPtrSpec.qsort.qsort_int_prefix [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "qsort" ) ) (Specs.qsort.qsort_int_prefix (programVariables := programVariables))

noncomputable def Specs.malloc.malloc_int [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I32))], (CT_pointer (CT_basic CT_void)))
(fun (size : Int) =>
  (“ ((0 : Int) <= cap) ” &&
  “ (size = (cap * sizeof(INT))) ”
  &&  emp))
(fun (size : Int) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ”
  &&  (intArray.undef_full retval cap))) F)

noncomputable def FnPtrSpec.malloc.malloc_int [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc" ) ) (Specs.malloc.malloc_int (programVariables := programVariables))

noncomputable def Specs.cmpi.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL x : Int,
ALL y : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic CT_void)), (CT_pointer (CT_basic CT_void))], (CT_basic (CT_int Signed I32)))
(fun ((A, B) : Int × Int) =>
  (“ ((0 : Int) <= x) ” &&
  “ (x <= 100000) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= 100000) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y))))
(fun ((A, B) : Int × Int) (retval : Int) =>
  (“ (retval = (x - y)) ”
  &&  ((A) # Int |-> (x))
  ** ((B) # Int |-> (y)))) F)

noncomputable def FnPtrSpec.cmpi.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "cmpi" ) ) (Specs.cmpi.default (programVariables := programVariables))

noncomputable def Specs.gcdll.gcdll_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64)))
(fun ((a, b) : Int × Int) =>
  (“ ((0 : Int) <= a) ” &&
  “ (a <= 1000000000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b <= 1000000000) ”
  &&  emp))
(fun ((a, b) : Int × Int) (retval : Int) =>
  (“ (GcdResult a b retval) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.gcdll.gcdll_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "gcdll" ) ) (Specs.gcdll.gcdll_spec (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program_spec
