import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P086_639D_bear_and_contribution_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL contributions : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic (CT_int Signed I64)))
(fun ((values, (n, (k, (b, (c, (shifted, (cand_t, (cand_base, heap)))))))) : Int × Int × Int × Int × Int × Int × Int × Int × Int) =>
  (“ (2 <= k) ” &&
  “ (k <= ((@Zlength Int) (contributions))) ” &&
  “ (1 <= b) ” &&
  “ (b <= 1000) ” &&
  “ (1 <= c) ” &&
  “ (c <= 1000) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((-1000000000) <= (Znth i contributions (0 : Int))) ∧ ((Znth i contributions (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (contributions))) ”
  &&  (int64Array.full values n contributions)
  ** (int64Array.full_shape shifted n)
  ** (int64Array.full_shape cand_t n)
  ** (int64Array.full_shape cand_base n)
  ** (int64Array.full_shape heap n)))
(fun ((values, (n, (k, (b, (c, (shifted, (cand_t, (cand_base, heap)))))))) : Int × Int × Int × Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (Spec k b c contributions retval) ”
  &&  (int64Array.full values n contributions)
  ** (int64Array.full_shape shifted n)
  ** (int64Array.full_shape cand_t n)
  ** (int64Array.full_shape cand_base n)
  ** (int64Array.full_shape heap n))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.sort_candidates.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL t0 : (List Int),
ALL b0 : (List Int),
ALL tlo : Int,
ALL thi : Int,
ALL blo : Int,
ALL bhi : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((cand_t, (cand_base, n)) : Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (t0)) = n) ” &&
  “ (((@Zlength Int) (b0)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((tlo <= (Znth i t0 (0 : Int))) ∧ ((Znth i t0 (0 : Int)) <= thi)) ∧ (blo <= (Znth i b0 (0 : Int)))) ∧ ((Znth i b0 (0 : Int)) <= bhi))) ”
  &&  (int64Array.full cand_t n t0)
  ** (int64Array.full cand_base n b0)))
(fun ((cand_t, (cand_base, n)) : Int × Int × Int) (_ : Unit) =>
  (EX t1 : (List Int), EX b1 : (List Int),
  “ (((@Zlength Int) (t1)) = n) ” &&
  “ (((@Zlength Int) (b1)) = n) ” &&
  “ (ZipPerm t0 b0 t1 b1) ” &&
  “ (Nondecreasing t1) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((tlo <= (Znth i t1 (0 : Int))) ∧ ((Znth i t1 (0 : Int)) <= thi)) ∧ (blo <= (Znth i b1 (0 : Int)))) ∧ ((Znth i b1 (0 : Int)) <= bhi))) ”
  &&  (int64Array.full cand_t n t1)
  ** (int64Array.full cand_base n b1))) F)

noncomputable def FnPtrSpec.sort_candidates.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "sort_candidates" ) ) (Specs.sort_candidates.default (programVariables := programVariables))

noncomputable def Specs.sift_candidates.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
ALL t0 : (List Int),
ALL b0 : (List Int),
ALL tlo : Int,
ALL thi : Int,
ALL blo : Int,
ALL bhi : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((cand_t, (cand_base, (root, hi))) : Int × Int × Int × Int) =>
  (“ ((0 : Int) <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < cap) ” &&
  “ (cap <= 200000) ” &&
  “ (((@Zlength Int) (t0)) = cap) ” &&
  “ (((@Zlength Int) (b0)) = cap) ” &&
  “ (HeapOrderedFrom t0 (hi + 1) (root + 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < cap)) -> ((((tlo <= (Znth i t0 (0 : Int))) ∧ ((Znth i t0 (0 : Int)) <= thi)) ∧ (blo <= (Znth i b0 (0 : Int)))) ∧ ((Znth i b0 (0 : Int)) <= bhi))) ”
  &&  (int64Array.full cand_t cap t0)
  ** (int64Array.full cand_base cap b0)))
(fun ((cand_t, (cand_base, (root, hi))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX t1 : (List Int), EX b1 : (List Int),
  “ (((@Zlength Int) (t1)) = cap) ” &&
  “ (((@Zlength Int) (b1)) = cap) ” &&
  “ (HeapOrderedFrom t1 (hi + 1) root) ” &&
  “ (ZipPerm t0 b0 t1 b1) ” &&
  “ (((@sublist Int) ((hi + 1)) (cap) (t1)) = ((@sublist Int) ((hi + 1)) (cap) (t0))) ” &&
  “ (((@sublist Int) ((hi + 1)) (cap) (b1)) = ((@sublist Int) ((hi + 1)) (cap) (b0))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < cap)) -> ((((tlo <= (Znth i t1 (0 : Int))) ∧ ((Znth i t1 (0 : Int)) <= thi)) ∧ (blo <= (Znth i b1 (0 : Int)))) ∧ ((Znth i b1 (0 : Int)) <= bhi))) ”
  &&  (int64Array.full cand_t cap t1)
  ** (int64Array.full cand_base cap b1))) F)

noncomputable def FnPtrSpec.sift_candidates.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "sift_candidates" ) ) (Specs.sift_candidates.default (programVariables := programVariables))

noncomputable def Specs.hpop.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
ALL l : (List Int),
ALL hs : Int,
ALL sm : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic CT_void))
(fun ((heap, (hsize, hsum)) : Int × Int × Int) =>
  (“ (1 <= hs) ” &&
  “ (hs <= cap) ” &&
  “ (cap <= 200000) ” &&
  “ (((@Zlength Int) (l)) = cap) ” &&
  “ (HeapOrdered l hs) ” &&
  “ (sm = (ZSum (((@sublist Int) ((0 : Int)) (hs) (l))))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < hs)) -> (((-1000000000000) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) <= 1000000000000))) ” &&
  “ ((-300000000000000000) <= sm) ” &&
  “ (sm <= 300000000000000000) ”
  &&  (int64Array.full heap cap l)
  ** ((hsize) # Int |-> (hs))
  ** ((hsum) # Int64 |-> (sm))))
(fun ((heap, (hsize, hsum)) : Int × Int × Int) (_ : Unit) =>
  (EX l1 : (List Int),
  “ (((@Zlength Int) (l1)) = cap) ” &&
  “ (HeapOrdered l1 (hs - 1)) ” &&
  “ (Permutation ((@sublist Int) ((0 : Int)) (hs) (l)) ((Znth (0 : Int) l (0 : Int)) :: ((@sublist Int) ((0 : Int)) ((hs - 1)) (l1)))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < hs)) -> ((Znth i l (0 : Int)) <= (Znth (0 : Int) l (0 : Int)))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (hs - 1))) -> (((-1000000000000) <= (Znth i l1 (0 : Int))) ∧ ((Znth i l1 (0 : Int)) <= 1000000000000))) ”
  &&  (int64Array.full heap cap l1)
  ** ((hsize) # Int |-> ((hs - 1)))
  ** ((hsum) # Int64 |-> ((sm - (Znth (0 : Int) l (0 : Int))))))) F)

noncomputable def FnPtrSpec.hpop.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "hpop" ) ) (Specs.hpop.default (programVariables := programVariables))

noncomputable def Specs.hpush.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I64))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cap : Int,
ALL l : (List Int),
ALL hs : Int,
ALL sm : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I64))], (CT_basic CT_void))
(fun ((heap, (hsize, (hsum, v))) : Int × Int × Int × Int) =>
  (“ ((0 : Int) <= hs) ” &&
  “ (hs < cap) ” &&
  “ (cap <= 200000) ” &&
  “ (((@Zlength Int) (l)) = cap) ” &&
  “ (HeapOrdered l hs) ” &&
  “ (sm = (ZSum (((@sublist Int) ((0 : Int)) (hs) (l))))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < hs)) -> (((-1000000000000) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) <= 1000000000000))) ” &&
  “ ((-1000000000000) <= v) ” &&
  “ (v <= 1000000000000) ” &&
  “ ((-300000000000000000) <= sm) ” &&
  “ (sm <= 300000000000000000) ”
  &&  (int64Array.full heap cap l)
  ** ((hsize) # Int |-> (hs))
  ** ((hsum) # Int64 |-> (sm))))
(fun ((heap, (hsize, (hsum, v))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX l1 : (List Int),
  “ (((@Zlength Int) (l1)) = cap) ” &&
  “ (HeapOrdered l1 (hs + 1)) ” &&
  “ (Permutation ((@sublist Int) ((0 : Int)) ((hs + 1)) (l1)) (v :: ((@sublist Int) ((0 : Int)) (hs) (l)))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (hs + 1))) -> (((-1000000000000) <= (Znth i l1 (0 : Int))) ∧ ((Znth i l1 (0 : Int)) <= 1000000000000))) ”
  &&  (int64Array.full heap cap l1)
  ** ((hsize) # Int |-> ((hs + 1)))
  ** ((hsum) # Int64 |-> ((sm + v))))) F)

noncomputable def FnPtrSpec.hpush.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "hpush" ) ) (Specs.hpush.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_c_program_spec
