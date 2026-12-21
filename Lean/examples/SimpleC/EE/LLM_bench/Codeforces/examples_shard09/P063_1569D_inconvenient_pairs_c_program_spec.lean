import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_lib
import AUXLib.MonotonicList

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program
open CF09P063
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P063_1569D_inconvenient_pairs_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL __default : (Int × Int),
ALL x_lines : (List Int),
ALL y_lines : (List Int),
ALL people : (List (Int × Int)),
ALL person_x : (List Int),
ALL person_y : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I64)))
(fun ((xs, (n, (ys, (m, (px, (py, (k, (va_grp, (va_key, (ha_grp, ha_key)))))))))) : Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) =>
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_lines (0 : Int))) ∧ ((Znth i x_lines (0 : Int)) <= 1000000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_lines (0 : Int))) ∧ ((Znth i y_lines (0 : Int)) <= 1000000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i people __default)))) ∧ (((@Prod.fst Int Int) ((Znth i people __default))) <= 1000000)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth i people __default))))) ∧ (((@Prod.snd Int Int) ((Znth i people __default))) <= 1000000))) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((Znth i person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth i people __default)))) ∧ ((Znth i person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth i people __default)))))) ”
  &&  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full_shape va_grp k)
  ** (intArray.full_shape va_key k)
  ** (intArray.full_shape ha_grp k)
  ** (intArray.full_shape ha_key k)))
(fun ((xs, (n, (ys, (m, (px, (py, (k, (va_grp, (va_key, (ha_grp, ha_key)))))))))) : Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (Spec x_lines y_lines people retval) ”
  &&  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full_shape va_grp k)
  ** (intArray.full_shape va_key k)
  ** (intArray.full_shape ha_grp k)
  ** (intArray.full_shape ha_key k))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.count_pairs.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL groups : (List Int),
ALL keys : (List Int),
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I64)))
(fun ((grp, (key, cnt)) : Int × Int × Int) =>
  (“ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ”
  &&  (intArray.full grp cnt groups)
  ** (intArray.full key cnt keys)))
(fun ((grp, (key, cnt)) : Int × Int × Int) (retval : Int) =>
  (EX groups_after : (List Int), EX keys_after : (List Int),
  “ (((@Zlength Int) (groups_after)) = cnt) ” &&
  “ (((@Zlength Int) (keys_after)) = cnt) ” &&
  “ (ParallelPermutation groups keys groups_after keys_after) ” &&
  “ (PairCountPrefix groups keys cnt retval) ”
  &&  (intArray.full grp cnt groups_after)
  ** (intArray.full key cnt keys_after))) F)

noncomputable def FnPtrSpec.count_pairs.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "count_pairs" ) ) (Specs.count_pairs.default (programVariables := programVariables))

noncomputable def Specs.sort_items.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL groups : (List Int),
ALL keys : (List Int),
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((grp, (key, cnt)) : Int × Int × Int) =>
  (“ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ”
  &&  (intArray.full grp cnt groups)
  ** (intArray.full key cnt keys)))
(fun ((grp, (key, cnt)) : Int × Int × Int) (_ : Unit) =>
  (EX groups_after : (List Int), EX keys_after : (List Int),
  “ (((@Zlength Int) (groups_after)) = cnt) ” &&
  “ (((@Zlength Int) (keys_after)) = cnt) ” &&
  “ (ParallelPermutation groups keys groups_after keys_after) ” &&
  “ (ItemsIncreasing groups_after keys_after) ”
  &&  (intArray.full grp cnt groups_after)
  ** (intArray.full key cnt keys_after))) F)

noncomputable def FnPtrSpec.sort_items.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "sort_items" ) ) (Specs.sort_items.default (programVariables := programVariables))

noncomputable def Specs.sift_items.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL groups : (List Int),
ALL keys : (List Int),
ALL n : Int,
ALL cap : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((grp, (key, (root, upper))) : Int × Int × Int × Int) =>
  (“ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = n) ” &&
  “ (((@Zlength Int) (keys)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= upper) ” &&
  “ (HeapOrderedExceptAtFromItems groups keys root upper root) ” &&
  “ (ExtractionFrameItems groups keys (upper + 1)) ”
  &&  (intArray.full grp n groups)
  ** (intArray.full key n keys)))
(fun ((grp, (key, (root, upper))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX groups_after : (List Int), EX keys_after : (List Int),
  “ (((@Zlength Int) (groups_after)) = n) ” &&
  “ (((@Zlength Int) (keys_after)) = n) ” &&
  “ (ParallelPermutation groups keys groups_after keys_after) ” &&
  “ (HeapParentsFromItems groups_after keys_after root upper) ” &&
  “ (ExtractionFrameItems groups_after keys_after (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_after)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_after)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full grp n groups_after)
  ** (intArray.full key n keys_after))) F)

noncomputable def FnPtrSpec.sift_items.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "sift_items" ) ) (Specs.sift_items.default (programVariables := programVariables))

noncomputable def Specs.item_less.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((grp1, (key1, (grp2, key2))) : Int × Int × Int × Int) =>
  (TT && emp ))
(fun ((grp1, (key1, (grp2, key2))) : Int × Int × Int × Int) (retval : Int) =>
  ((“ (retval = (0 : Int)) ” &&
  “ (ItemLe4 grp2 key2 grp1 key1) ”
  &&  emp)
  ||
  (“ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 grp1 key1 grp2 key2) ” &&
  “ (grp1 ≠ grp2) ”
  &&  emp)
  ||
  (“ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 grp1 key1 grp2 key2) ” &&
  “ (key1 ≠ key2) ”
  &&  emp))) F)

noncomputable def FnPtrSpec.item_less.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "item_less" ) ) (Specs.item_less.default (programVariables := programVariables))

noncomputable def Specs.strip.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL streets : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((s, (n, v)) : Int × Int × Int) =>
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ”
  &&  (intArray.full s n streets)))
(fun ((s, (n, v)) : Int × Int × Int) (retval : Int) =>
  (“ (StripIndex streets v retval) ”
  &&  (intArray.full s n streets))) F)

noncomputable def FnPtrSpec.strip.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strip" ) ) (Specs.strip.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program_spec
