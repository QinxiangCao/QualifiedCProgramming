import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program
import SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program
open SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance super_piano_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.superPiano.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I64)))
(fun ((arr, (n, (k, (L, R_2)))) : Int × Int × Int × Int × Int) =>
  (EX ps : (List Int), EX ans : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= n) ” &&
  “ (1 <= k) ” &&
  “ (((n + k) + 1) <= 200000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (PrefixSums l ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (INT_MIN)) ps) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) ps) ” &&
  “ (SuperPianoAnswerByPrefix ps n L R_2 k ans) ” &&
  “ ((-9223372036854775808) <= ans) ” &&
  “ (ans <= 9223372036854775807) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-1000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) l) ”
  &&  (intArray.full arr n l)))
(fun ((arr, (n, (k, (L, R_2)))) : Int × Int × Int × Int × Int) (retval : Int) =>
  (EX ps_2 : (List Int),
  “ (PrefixSums l ps_2) ” &&
  “ (SuperPianoAnswerByPrefix ps_2 n L R_2 k retval) ”
  &&  (intArray.full arr n l))) F)

noncomputable def FnPtrSpec.superPiano.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "superPiano" ) ) (Specs.superPiano.default (programVariables := programVariables))

noncomputable def Specs.piano_prefix_at.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL ps : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((pre, (len, index)) : Int × Int × Int) =>
  (“ ((0 : Int) <= index) ” &&
  “ (index < len) ”
  &&  (intArray.full pre len ps)))
(fun ((pre, (len, index)) : Int × Int × Int) (retval : Int) =>
  (“ (retval = (Znth index ps (0 : Int))) ”
  &&  (intArray.full pre len ps))) F)

noncomputable def FnPtrSpec.piano_prefix_at.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "piano_prefix_at" ) ) (Specs.piano_prefix_at.default (programVariables := programVariables))

noncomputable def Specs.build_initial_frontier.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL ps : (List Int),
ALL st_slots : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((pre, (n, (L, (R_2, (st, (cap, (heap_value, (heap_start, (heap_lo, (heap_hi, heap_best)))))))))) : Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= L) ” &&
  “ (L <= R_2) ” &&
  “ (R_2 <= n) ” &&
  “ (((n - L) + 1) <= cap) ” &&
  “ (cap <= 200000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-100000000))) ps) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100000000)) ps) ” &&
  “ (((@Zlength Int) (ps)) = (n + 1)) ” &&
  “ (PianoSparseTable ps st_slots (n + 1)) ”
  &&  (intArray.full pre (n + 1) ps)
  ** (intArray.full st ((n + 1) * 17) st_slots)
  ** (intArray.undef_full heap_value cap)
  ** (intArray.undef_full heap_start cap)
  ** (intArray.undef_full heap_lo cap)
  ** (intArray.undef_full heap_hi cap)
  ** (intArray.undef_full heap_best cap)))
(fun ((pre, (n, (L, (R_2, (st, (cap, (heap_value, (heap_start, (heap_lo, (heap_hi, heap_best)))))))))) : Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (EX slots : (List ((((Int × Int) × Int) × Int) × Int)), EX vals : (List Int), EX starts : (List Int), EX los : (List Int), EX his : (List Int), EX bests : (List Int),
  “ (retval = ((n - L) + 1)) ” &&
  “ (((@Zlength ((((Int × Int) × Int) × Int) × Int)) (slots)) = cap) ” &&
  “ (NodeArrays slots vals starts los his bests) ” &&
  “ (NodeHeapState slots retval) ” &&
  “ (InitialFrontierState ps n L R_2 ((@sublist ((((Int × Int) × Int) × Int) × Int)) ((0 : Int)) (retval) (slots))) ”
  &&  (intArray.full pre (n + 1) ps)
  ** (intArray.full st ((n + 1) * 17) st_slots)
  ** (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests))) F)

noncomputable def FnPtrSpec.build_initial_frontier.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "build_initial_frontier" ) ) (Specs.build_initial_frontier.default (programVariables := programVariables))

noncomputable def Specs.frontier_push.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL vals : (List Int),
ALL starts : (List Int),
ALL los : (List Int),
ALL his : (List Int),
ALL bests : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, (size, (value, (start, (lo, (hi, best))))))))))) : Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= size) ” &&
  “ (size < cap) ” &&
  “ (((@Zlength ((((Int × Int) × Int) × Int) × Int)) ((PianoNodes (vals) (starts) (los) (his) (bests)))) = cap) ” &&
  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests) ” &&
  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size) ”
  &&  (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests)))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, (size, (value, (start, (lo, (hi, best))))))))))) : Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX slots_out : (List ((((Int × Int) × Int) × Int) × Int)), EX vals_out : (List Int), EX starts_out : (List Int), EX los_out : (List Int), EX his_out : (List Int), EX bests_out : (List Int),
  “ (((@Zlength ((((Int × Int) × Int) × Int) × Int)) (slots_out)) = cap) ” &&
  “ (NodeArrays slots_out vals_out starts_out los_out his_out bests_out) ” &&
  “ (NodeHeapState slots_out (size + 1)) ” &&
  “ (FrontierPushFields (PianoNodes (vals) (starts) (los) (his) (bests)) size value start lo hi best slots_out) ”
  &&  (intArray.full heap_value cap vals_out)
  ** (intArray.full heap_start cap starts_out)
  ** (intArray.full heap_lo cap los_out)
  ** (intArray.full heap_hi cap his_out)
  ** (intArray.full heap_best cap bests_out))) F)

noncomputable def FnPtrSpec.frontier_push.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "frontier_push" ) ) (Specs.frontier_push.default (programVariables := programVariables))

noncomputable def Specs.frontier_pop_only.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL vals : (List Int),
ALL starts : (List Int),
ALL los : (List Int),
ALL his : (List Int),
ALL bests : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, size)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) < size) ” &&
  “ (size <= cap) ” &&
  “ (cap <= 200000) ” &&
  “ (((@Zlength ((((Int × Int) × Int) × Int) × Int)) ((PianoNodes (vals) (starts) (los) (his) (bests)))) = cap) ” &&
  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests) ” &&
  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size) ”
  &&  (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests)))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, size)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX slots_out : (List ((((Int × Int) × Int) × Int) × Int)), EX vals_out : (List Int), EX starts_out : (List Int), EX los_out : (List Int), EX his_out : (List Int), EX bests_out : (List Int),
  “ (((@Zlength ((((Int × Int) × Int) × Int) × Int)) (slots_out)) = cap) ” &&
  “ (NodeArrays slots_out vals_out starts_out los_out his_out bests_out) ” &&
  “ (NodeHeapState slots_out (size - 1)) ” &&
  “ (FrontierPopTop (PianoNodes (vals) (starts) (los) (his) (bests)) size slots_out) ”
  &&  (intArray.full heap_value cap vals_out)
  ** (intArray.full heap_start cap starts_out)
  ** (intArray.full heap_lo cap los_out)
  ** (intArray.full heap_hi cap his_out)
  ** (intArray.full heap_best cap bests_out))) F)

noncomputable def FnPtrSpec.frontier_pop_only.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "frontier_pop_only" ) ) (Specs.frontier_pop_only.default (programVariables := programVariables))

noncomputable def Specs.frontier_top_best.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL vals : (List Int),
ALL starts : (List Int),
ALL los : (List Int),
ALL his : (List Int),
ALL bests : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, size)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) < size) ” &&
  “ (size <= cap) ” &&
  “ (((@Zlength ((((Int × Int) × Int) × Int) × Int)) ((PianoNodes (vals) (starts) (los) (his) (bests)))) = cap) ” &&
  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests) ” &&
  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size) ”
  &&  (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests)))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, size)))))) : Int × Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (retval = (heap_top_best ((PianoNodes (vals) (starts) (los) (his) (bests))))) ” &&
  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests) ” &&
  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size) ”
  &&  (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests))) F)

noncomputable def FnPtrSpec.frontier_top_best.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "frontier_top_best" ) ) (Specs.frontier_top_best.default (programVariables := programVariables))

noncomputable def Specs.frontier_top_hi.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL vals : (List Int),
ALL starts : (List Int),
ALL los : (List Int),
ALL his : (List Int),
ALL bests : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, size)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) < size) ” &&
  “ (size <= cap) ” &&
  “ (((@Zlength ((((Int × Int) × Int) × Int) × Int)) ((PianoNodes (vals) (starts) (los) (his) (bests)))) = cap) ” &&
  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests) ” &&
  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size) ”
  &&  (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests)))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, size)))))) : Int × Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (retval = (heap_top_hi ((PianoNodes (vals) (starts) (los) (his) (bests))))) ” &&
  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests) ” &&
  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size) ”
  &&  (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests))) F)

noncomputable def FnPtrSpec.frontier_top_hi.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "frontier_top_hi" ) ) (Specs.frontier_top_hi.default (programVariables := programVariables))

noncomputable def Specs.frontier_top_lo.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL vals : (List Int),
ALL starts : (List Int),
ALL los : (List Int),
ALL his : (List Int),
ALL bests : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, size)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) < size) ” &&
  “ (size <= cap) ” &&
  “ (((@Zlength ((((Int × Int) × Int) × Int) × Int)) ((PianoNodes (vals) (starts) (los) (his) (bests)))) = cap) ” &&
  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests) ” &&
  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size) ”
  &&  (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests)))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, size)))))) : Int × Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (retval = (heap_top_lo ((PianoNodes (vals) (starts) (los) (his) (bests))))) ” &&
  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests) ” &&
  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size) ”
  &&  (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests))) F)

noncomputable def FnPtrSpec.frontier_top_lo.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "frontier_top_lo" ) ) (Specs.frontier_top_lo.default (programVariables := programVariables))

noncomputable def Specs.frontier_top_start.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL vals : (List Int),
ALL starts : (List Int),
ALL los : (List Int),
ALL his : (List Int),
ALL bests : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, size)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) < size) ” &&
  “ (size <= cap) ” &&
  “ (((@Zlength ((((Int × Int) × Int) × Int) × Int)) ((PianoNodes (vals) (starts) (los) (his) (bests)))) = cap) ” &&
  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests) ” &&
  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size) ”
  &&  (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests)))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, size)))))) : Int × Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (retval = (heap_top_start ((PianoNodes (vals) (starts) (los) (his) (bests))))) ” &&
  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests) ” &&
  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size) ”
  &&  (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests))) F)

noncomputable def FnPtrSpec.frontier_top_start.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "frontier_top_start" ) ) (Specs.frontier_top_start.default (programVariables := programVariables))

noncomputable def Specs.frontier_top_value.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL vals : (List Int),
ALL starts : (List Int),
ALL los : (List Int),
ALL his : (List Int),
ALL bests : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, size)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) < size) ” &&
  “ (size <= cap) ” &&
  “ (((@Zlength ((((Int × Int) × Int) × Int) × Int)) ((PianoNodes (vals) (starts) (los) (his) (bests)))) = cap) ” &&
  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests) ” &&
  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size) ”
  &&  (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests)))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, size)))))) : Int × Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (retval = (heap_top_value ((PianoNodes (vals) (starts) (los) (his) (bests))))) ” &&
  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests) ” &&
  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size) ”
  &&  (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests))) F)

noncomputable def FnPtrSpec.frontier_top_value.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "frontier_top_value" ) ) (Specs.frontier_top_value.default (programVariables := programVariables))

noncomputable def Specs.piano_swap_node.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL vals : (List Int),
ALL starts : (List Int),
ALL los : (List Int),
ALL his : (List Int),
ALL bests : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, (a, b))))))) : Int × Int × Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= a) ” &&
  “ (a < cap) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b < cap) ” &&
  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests) ”
  &&  (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests)))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, (a, b))))))) : Int × Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX vals_out : (List Int), EX starts_out : (List Int), EX los_out : (List Int), EX his_out : (List Int), EX bests_out : (List Int),
  “ (NodeArrays (PianoSwap ((PianoNodes (vals) (starts) (los) (his) (bests))) (a) (b)) vals_out starts_out los_out his_out bests_out) ”
  &&  (intArray.full heap_value cap vals_out)
  ** (intArray.full heap_start cap starts_out)
  ** (intArray.full heap_lo cap los_out)
  ** (intArray.full heap_hi cap his_out)
  ** (intArray.full heap_best cap bests_out))) F)

noncomputable def FnPtrSpec.piano_swap_node.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "piano_swap_node" ) ) (Specs.piano_swap_node.default (programVariables := programVariables))

noncomputable def Specs.piano_set_node.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL vals : (List Int),
ALL starts : (List Int),
ALL los : (List Int),
ALL his : (List Int),
ALL bests : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, (index, (value, (start, (lo, (hi, best))))))))))) : Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= index) ” &&
  “ (index < cap) ” &&
  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests) ”
  &&  (intArray.full heap_value cap vals)
  ** (intArray.full heap_start cap starts)
  ** (intArray.full heap_lo cap los)
  ** (intArray.full heap_hi cap his)
  ** (intArray.full heap_best cap bests)))
(fun ((heap_value, (heap_start, (heap_lo, (heap_hi, (heap_best, (cap, (index, (value, (start, (lo, (hi, best))))))))))) : Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX vals_out : (List Int), EX starts_out : (List Int), EX los_out : (List Int), EX his_out : (List Int), EX bests_out : (List Int),
  “ (NodeArrays ((@replace_Znth ((((Int × Int) × Int) × Int) × Int)) (index) ((mkNode (value) (start) (lo) (hi) (best))) ((PianoNodes (vals) (starts) (los) (his) (bests)))) vals_out starts_out los_out his_out bests_out) ”
  &&  (intArray.full heap_value cap vals_out)
  ** (intArray.full heap_start cap starts_out)
  ** (intArray.full heap_lo cap los_out)
  ** (intArray.full heap_hi cap his_out)
  ** (intArray.full heap_best cap bests_out))) F)

noncomputable def FnPtrSpec.piano_set_node.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "piano_set_node" ) ) (Specs.piano_set_node.default (programVariables := programVariables))

noncomputable def Specs.query_argmax.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL ps : (List Int),
ALL st_slots : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((pre, (len, (st, (lo, hi)))) : Int × Int × Int × Int × Int) =>
  (“ (1 <= len) ” &&
  “ (len <= 100001) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi < len) ” &&
  “ (PianoSparseTable ps st_slots len) ”
  &&  (intArray.full pre len ps)
  ** (intArray.full st (len * 17) st_slots)))
(fun ((pre, (len, (st, (lo, hi)))) : Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (lo <= retval) ” &&
  “ (retval <= hi) ” &&
  “ (RangeArgmax ps lo hi retval) ”
  &&  (intArray.full pre len ps)
  ** (intArray.full st (len * 17) st_slots))) F)

noncomputable def FnPtrSpec.query_argmax.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "query_argmax" ) ) (Specs.query_argmax.default (programVariables := programVariables))

noncomputable def Specs.build_sparse_argmax.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL ps : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((pre, (len, st)) : Int × Int × Int) =>
  (“ (1 <= len) ” &&
  “ (len <= 100001) ”
  &&  (intArray.full pre len ps)
  ** (intArray.undef_full st (len * 17))))
(fun ((pre, (len, st)) : Int × Int × Int) (_ : Unit) =>
  (EX table : (List Int),
  “ (PianoSparseTable ps table len) ”
  &&  (intArray.full pre len ps)
  ** (intArray.full st (len * 17) table))) F)

noncomputable def FnPtrSpec.build_sparse_argmax.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "build_sparse_argmax" ) ) (Specs.build_sparse_argmax.default (programVariables := programVariables))

noncomputable def Specs.build_prefix.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((arr, (n, pre)) : Int × Int × Int) =>
  (EX ps : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (PrefixSums l ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (INT_MIN)) ps) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-1000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) l) ”
  &&  (intArray.full arr n l)
  ** (intArray.undef_full pre (n + 1))))
(fun ((arr, (n, pre)) : Int × Int × Int) (_ : Unit) =>
  (EX ps_2 : (List Int),
  “ (PrefixSums l ps_2) ”
  &&  (intArray.full arr n l)
  ** (intArray.full pre (n + 1) ps_2))) F)

noncomputable def FnPtrSpec.build_prefix.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "build_prefix" ) ) (Specs.build_prefix.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_c_program_spec
