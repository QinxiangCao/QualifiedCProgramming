import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P032_1561C_deep_down_below_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL __default : (List Int),
ALL caves : (List (List Int)),
ALL requirements : (List Int),
ALL gains : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I64)))
(fun ((req, (gain, n)) : Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000))) ” &&
  “ (((@Zlength Int) ((List.flatten (caves)))) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength (List Int)) (caves))) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (CaveSummaryBridge caves requirements gains) ”
  &&  (int64Array.full req n requirements)
  ** (int64Array.full gain n gains)))
(fun ((req, (gain, n)) : Int × Int × Int) (retval : Int) =>
  (EX req_after : (List Int), EX gain_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib.Spec  caves retval) ” &&
  “ (((@Zlength Int) (req_after)) = n) ” &&
  “ (((@Zlength Int) (gain_after)) = n) ”
  &&  (int64Array.full req n req_after)
  ** (int64Array.full gain n gain_after))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.sort_caves.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL requirements : (List Int),
ALL gains : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((req, (gain, n)) : Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ”
  &&  (int64Array.full req n requirements)
  ** (int64Array.full gain n gains)))
(fun ((req, (gain, n)) : Int × Int × Int) (_ : Unit) =>
  (EX requirements_after : (List Int), EX gains_after : (List Int),
  “ (((@Zlength Int) (requirements_after)) = n) ” &&
  “ (((@Zlength Int) (gains_after)) = n) ” &&
  “ (ParallelPermutation requirements gains requirements_after gains_after) ” &&
  “ (increasing requirements_after) ”
  &&  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after))) F)

noncomputable def FnPtrSpec.sort_caves.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "sort_caves" ) ) (Specs.sort_caves.default (programVariables := programVariables))

noncomputable def Specs.sift_caves.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL requirements : (List Int),
ALL gains : (List Int),
ALL n : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((req, (gain, (root, hi))) : Int × Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ (HeapOrderedExceptAtFrom requirements root hi root) ”
  &&  (int64Array.full req n requirements)
  ** (int64Array.full gain n gains)))
(fun ((req, (gain, (root, hi))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX requirements_after : (List Int), EX gains_after : (List Int),
  “ (((@Zlength Int) (requirements_after)) = n) ” &&
  “ (((@Zlength Int) (gains_after)) = n) ” &&
  “ (ParallelPermutation requirements gains requirements_after gains_after) ” &&
  “ (HeapParentsFrom requirements_after root hi) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_after)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_after)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after))) F)

noncomputable def FnPtrSpec.sift_caves.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "sift_caves" ) ) (Specs.sift_caves.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program_spec
