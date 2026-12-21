import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_lib
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P051_986A_fair_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL __default : (Int × Int),
ALL __default_2 : (List Int),
ALL tree_edges : (List (Int × Int)),
ALL goods : (List Int),
ALL edge_u : (List Int),
ALL edge_v : (List Int),
ALL dist_before : (List (List Int)),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic CT_void))
(fun ((n, (m, (k, (s, (a, (eu, (ev, cost))))))) : Int × Int × Int × Int × Int × Int × Int × Int) =>
  (“ (Pre k s tree_edges goods) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= s) ” &&
  “ (s <= k) ” &&
  “ (k <= 100) ” &&
  “ (k <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (tree_edges)))) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (tree_edges))) ” &&
  “ (((@Zlength Int) (edge_u)) = m) ” &&
  “ (((@Zlength Int) (edge_v)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) ” &&
  “ (((@Zlength (List Int)) (dist_before)) = 105) ” &&
  “ forall (c : Int), ((((0 : Int) <= c) ∧ (c < 105)) -> (((@Zlength Int) ((Znth c dist_before __default_2))) = 100005)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.undef_seg cost 1 (n + 1))
  ** (intArray.undef_seg ( &( "head_" ) ) 1 (n + 1))
  ** (intArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.undef_full ( &( "tmp_" ) ) k)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_before)))
(fun ((n, (m, (k, (s, (a, (eu, (ev, cost))))))) : Int × Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX out : (List Int), EX head_after : (List Int), EX nxt_after : (List Int), EX to_after : (List Int), EX tmp_after : (List Int), EX dist_after : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_lib.Spec  k s tree_edges goods out) ” &&
  “ (((@Zlength Int) (out)) = n) ” &&
  “ (((@Zlength (List Int)) (dist_after)) = 105) ” &&
  “ forall (c : Int), ((((0 : Int) <= c) ∧ (c < 105)) -> (((@Zlength Int) ((Znth c dist_after __default_2))) = 100005)) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.full eu m edge_u)
  ** (intArray.full ev m edge_v)
  ** (int64Array.seg cost 1 (n + 1) out)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) head_after)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nxt_after)
  ** (intArray.full ( &( "to_" ) ) (2 * m) to_after)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full ( &( "tmp_" ) ) k tmp_after)
  ** (intArray2.full ( &( "dist_" ) ) 105 100005 dist_after))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.bfs_type.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL m : Int,
ALL edges : (List (Int × Int)),
ALL goods : (List Int),
ALL hd : (List Int),
ALL nx : (List Int),
ALL tlst : (List Int),
ALL dist_before : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((n, (a, (c, dist))) : Int × Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 100) ” &&
  “ (n = ((@Zlength Int) (goods))) ” &&
  “ (m = ((@Zlength (Int × Int)) (edges))) ” &&
  “ (AdjBuild n m edges hd nx tlst) ” &&
  “ (NxtRange m nx) ” &&
  “ (ArcToRange n m tlst) ” &&
  “ (((@Zlength Int) (dist_before)) = 100005) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full dist 100005 dist_before)))
(fun ((n, (a, (c, dist))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX dist_after : (List Int),
  “ (((@Zlength Int) (dist_after)) = 100005) ” &&
  “ (BfsRowResult n edges goods c dist_after) ”
  &&  (intArray.seg a 1 (n + 1) goods)
  ** (intArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (intArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (intArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (intArray.undef_full ( &( "queue_" ) ) n)
  ** (intArray.full dist 100005 dist_after))) F)

noncomputable def FnPtrSpec.bfs_type.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "bfs_type" ) ) (Specs.bfs_type.default (programVariables := programVariables))

noncomputable def Specs.quicksort.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((arr, n) : Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ”
  &&  (intArray.full arr n l)))
(fun ((arr, n) : Int × Int) (_ : Unit) =>
  (EX l1 : (List Int),
  “ (Permutation l l1) ” &&
  “ (mono_nondec l1) ”
  &&  (intArray.full arr n l1))) F)

noncomputable def FnPtrSpec.quicksort.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "quicksort" ) ) (Specs.quicksort.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program_spec
