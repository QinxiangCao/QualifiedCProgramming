import SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec
import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program
import SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program
import MonadLib.StateRelMonad.safeexec_lib
import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program
open SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program
open MonadLib MonadLib.StateRelMonad
open KruskalUnionFind
open SumLib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance kruskal_union_find_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.kruskal.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "mst_tree") 0))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL orig_u : (List Int),
ALL orig_v : (List Int),
ALL orig_w : (List Int),
ALL g : G,
ALL X : (Unit -> (St -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "mst_tree") 0)))
(fun ((u, (v, (w, (n, m)))) : Int × Int × Int × Int × Int) =>
  (“ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g)) (KruskalProg (g)) X) ”
  &&  (intArray.full u m orig_u)
  ** (intArray.full v m orig_v)
  ** (intArray.full w m orig_w)))
(fun ((u, (v, (w, (n, m)))) : Int × Int × Int × Int × Int) (retval : Int) =>
  (EX l_u : (List Int), EX l_v : (List Int), EX l_w : (List Int), EX edge_order : (List Int), EX lru : (List Int), EX lrv : (List Int), EX lrw : (List Int), EX rg : G, EX retval_ru : Int, EX retval_rv : Int, EX retval_rw : Int,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_result_graph_matches_array lru lrv lrw g rg) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "ru")) # Ptr |-> (retval_ru))
  ** (intArray.full retval_ru (n - 1) lru)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rv")) # Ptr |-> (retval_rv))
  ** (intArray.full retval_rv (n - 1) lrv)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rw")) # Ptr |-> (retval_rw))
  ** (intArray.full retval_rw (n - 1) lrw))) F)

noncomputable def FnPtrSpec.kruskal.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "kruskal" ) ) (Specs.kruskal.low_level_spec (programVariables := programVariables))

noncomputable def Specs.kruskal.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "mst_tree") 0))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL orig_u : (List Int),
ALL orig_v : (List Int),
ALL orig_w : (List Int),
ALL g : G,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "mst_tree") 0)))
(fun ((u, (v, (w, (n, m)))) : Int × Int × Int × Int × Int) =>
  (“ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (edge_arrays_ordered_by m orig_u orig_v orig_w orig_u orig_v orig_w (Zrange ((0 : Int)) (m))) ”
  &&  (intArray.full u m orig_u)
  ** (intArray.full v m orig_v)
  ** (intArray.full w m orig_w)))
(fun ((u, (v, (w, (n, m)))) : Int × Int × Int × Int × Int) (retval : Int) =>
  (EX l_u : (List Int), EX l_v : (List Int), EX l_w : (List Int), EX edge_order : (List Int), EX lru : (List Int), EX lrv : (List Int), EX lrw : (List Int), EX rg : G, EX retval_ru : Int, EX retval_rv : Int, EX retval_rw : Int,
  “ (return_is_mst g rg) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_result_graph_matches_array lru lrv lrw g rg) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full u m l_u)
  ** (intArray.full v m l_v)
  ** (intArray.full w m l_w)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "ru")) # Ptr |-> (retval_ru))
  ** (intArray.full retval_ru (n - 1) lru)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rv")) # Ptr |-> (retval_rv))
  ** (intArray.full retval_rv (n - 1) lrv)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rw")) # Ptr |-> (retval_rw))
  ** (intArray.full retval_rw (n - 1) lrw))) F)

noncomputable def FnPtrSpec.kruskal.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "kruskal" ) ) (Specs.kruskal.high_level_spec (programVariables := programVariables))

noncomputable def Specs.quickByWeight.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL orig_u : (List Int),
ALL orig_v : (List Int),
ALL orig_w : (List Int),
ALL edge_order : (List Int),
ALL l_u : (List Int),
ALL l_v : (List Int),
ALL l_w : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((u, (v, (w, n))) : Int × Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order) ”
  &&  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)))
(fun ((u, (v, (w, n))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX l_u1 : (List Int), EX l_v1 : (List Int), EX l_w1 : (List Int), EX edge_order1 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (after_sorted_edge_of_input n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ”
  &&  (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1))) F)

noncomputable def FnPtrSpec.quickByWeight.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "quickByWeight" ) ) (Specs.quickByWeight.default (programVariables := programVariables))

noncomputable def Specs.quickByWeightRange.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL orig_u : (List Int),
ALL orig_v : (List Int),
ALL orig_w : (List Int),
ALL edge_order : (List Int),
ALL l_u : (List Int),
ALL l_v : (List Int),
ALL l_w : (List Int),
ALL n : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((u, (v, (w, (left, right)))) : Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order) ”
  &&  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)))
(fun ((u, (v, (w, (left, right)))) : Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX l_u1 : (List Int), EX l_v1 : (List Int), EX l_w1 : (List Int), EX edge_order1 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right) ” &&
  “ (edge_arrays_range_sorted_by_weight l_w1 left right) ”
  &&  (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1))) F)

noncomputable def FnPtrSpec.quickByWeightRange.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "quickByWeightRange" ) ) (Specs.quickByWeightRange.default (programVariables := programVariables))

noncomputable def Specs.partitionByWeight.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL orig_u : (List Int),
ALL orig_v : (List Int),
ALL orig_w : (List Int),
ALL edge_order : (List Int),
ALL l_u : (List Int),
ALL l_v : (List Int),
ALL l_w : (List Int),
ALL n : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((u, (v, (w, (left, right)))) : Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u l_v l_w edge_order) ”
  &&  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)))
(fun ((u, (v, (w, (left, right)))) : Int × Int × Int × Int × Int) (retval : Int) =>
  (EX l_u1 : (List Int), EX l_v1 : (List Int), EX l_w1 : (List Int), EX edge_order1 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right) ” &&
  “ (edge_arrays_partitioned_by_weight_at l_w1 left right retval) ”
  &&  (intArray.full u n l_u1)
  ** (intArray.full v n l_v1)
  ** (intArray.full w n l_w1))) F)

noncomputable def FnPtrSpec.partitionByWeight.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "partitionByWeight" ) ) (Specs.partitionByWeight.default (programVariables := programVariables))

noncomputable def Specs.swap_edge.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL n : Int,
ALL l_u : (List Int),
ALL l_v : (List Int),
ALL l_w : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((u, (v, (w, (i, j)))) : Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (((@Zlength Int) (l_u)) = n) ” &&
  “ (((@Zlength Int) (l_v)) = n) ” &&
  “ (((@Zlength Int) (l_w)) = n) ”
  &&  (intArray.full u n l_u)
  ** (intArray.full v n l_v)
  ** (intArray.full w n l_w)))
(fun ((u, (v, (w, (i, j)))) : Int × Int × Int × Int × Int) (_ : Unit) =>
  (“ (((@Zlength Int) (l_u)) = n) ” &&
  “ (((@Zlength Int) (l_v)) = n) ” &&
  “ (((@Zlength Int) (l_w)) = n) ”
  &&  (intArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (l_u)))))
  ** (intArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (l_v)))))
  ** (intArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w (0 : Int))) (l_w))))))) F)

noncomputable def FnPtrSpec.swap_edge.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "swap_edge" ) ) (Specs.swap_edge.default (programVariables := programVariables))

noncomputable def Specs.swap_int.neq [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL x : Int,
ALL y : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((a, b) : Int × Int) =>
  (((a) # Int |-> (x))
  ** ((b) # Int |-> (y))))
(fun ((a, b) : Int × Int) (_ : Unit) =>
  (((a) # Int |-> (y))
  ** ((b) # Int |-> (x)))) F)

noncomputable def FnPtrSpec.swap_int.neq [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "swap_int" ) ) (Specs.swap_int.neq (programVariables := programVariables))

noncomputable def Specs.malloc_mst_tree.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_pointer (CT_struct (CTN_named "mst_tree") 0))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_pointer (CT_struct (CTN_named "mst_tree") 0)))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "mst_tree") ->ₛ "ru")) # Ptr |->_)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rv")) # Ptr |->_)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "rw")) # Ptr |->_))) F)

noncomputable def FnPtrSpec.malloc_mst_tree.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc_mst_tree" ) ) (Specs.malloc_mst_tree.default (programVariables := programVariables))

noncomputable def Specs.free_int_array.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL n : Int,
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun (a : Int) =>
  ((intArray.full a n l)))
(fun (a : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free_int_array.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free_int_array" ) ) (Specs.free_int_array.default (programVariables := programVariables))

noncomputable def Specs.malloc_int_array.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I32)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I32))))
(fun (n : Int) =>
  (“ (n > (0 : Int)) ”
  &&  emp))
(fun (n : Int) (retval : Int) =>
  ((intArray.undef_full retval n))) F)

noncomputable def FnPtrSpec.malloc_int_array.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc_int_array" ) ) (Specs.malloc_int_array.default (programVariables := programVariables))

noncomputable def Specs.uf_free.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "union_find") 0))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.Specs.uf_free.default (programVariables := programVariables)

noncomputable def FnPtrSpec.uf_free.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "uf_free" ) ) (Specs.uf_free.default (programVariables := programVariables))

noncomputable def Specs.uf_connected.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "union_find") 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.Specs.uf_connected.default (programVariables := programVariables)

noncomputable def FnPtrSpec.uf_connected.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "uf_connected" ) ) (Specs.uf_connected.default (programVariables := programVariables))

noncomputable def Specs.uf_union.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "union_find") 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.Specs.uf_union.default (programVariables := programVariables)

noncomputable def FnPtrSpec.uf_union.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "uf_union" ) ) (Specs.uf_union.default (programVariables := programVariables))

noncomputable def Specs.uf_find.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "union_find") 0)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.Specs.uf_find.default (programVariables := programVariables)

noncomputable def FnPtrSpec.uf_find.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "uf_find" ) ) (Specs.uf_find.default (programVariables := programVariables))

noncomputable def Specs.uf_create.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "union_find") 0))) :=
  SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program_spec.Specs.uf_create.default (programVariables := programVariables)

noncomputable def FnPtrSpec.uf_create.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "uf_create" ) ) (Specs.uf_create.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program_spec
