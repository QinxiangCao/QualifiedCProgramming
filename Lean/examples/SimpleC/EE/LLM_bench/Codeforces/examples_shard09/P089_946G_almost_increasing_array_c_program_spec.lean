import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program
open CF09P089
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P089_946G_almost_increasing_array_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL values : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((a, (n, (c, (dp0, (vals, (bit0, (bit1, bitX))))))) : Int × Int × Int × Int × Int × Int × Int × Int) =>
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (intArray.full a n values)
  ** (int64Array.full_shape c n)
  ** (intArray.full_shape dp0 n)
  ** (intArray.full_shape vals (2 * n))
  ** (intArray.full_shape bit0 ((2 * n) + 1))
  ** (intArray.full_shape bit1 ((2 * n) + 1))
  ** (intArray.full_shape bitX ((2 * n) + 1))))
(fun ((a, (n, (c, (dp0, (vals, (bit0, (bit1, bitX))))))) : Int × Int × Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (Spec values retval) ”
  &&  (intArray.full a n values)
  ** (int64Array.full_shape c n)
  ** (intArray.full_shape dp0 n)
  ** (intArray.full_shape vals (2 * n))
  ** (intArray.full_shape bit0 ((2 * n) + 1))
  ** (intArray.full_shape bit1 ((2 * n) + 1))
  ** (intArray.full_shape bitX ((2 * n) + 1)))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.rank_of.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL total : Int,
ALL vals_l : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((v, (vals, nvals)) : Int × Int × Int) =>
  (“ (1 <= nvals) ” &&
  “ (nvals <= total) ” &&
  “ (total <= 400000) ” &&
  “ (((@Zlength Int) (vals_l)) = total) ” &&
  “ ((-2000000000) <= v) ” &&
  “ (v <= 2000000000) ” &&
  “ (StrictIncPrefix vals_l nvals) ” &&
  “ (MemberPrefix vals_l nvals v) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-2000000000) <= (Znth k vals_l (0 : Int))) ∧ ((Znth k vals_l (0 : Int)) <= 2000000000))) ”
  &&  (intArray.full vals total vals_l)))
(fun ((v, (vals, nvals)) : Int × Int × Int) (retval : Int) =>
  (“ (RankResult vals_l nvals v retval) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= nvals) ”
  &&  (intArray.full vals total vals_l))) F)

noncomputable def FnPtrSpec.rank_of.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "rank_of" ) ) (Specs.rank_of.default (programVariables := programVariables))

noncomputable def Specs.quicksort.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "quicksort" ) ) (Specs.quicksort.default (programVariables := programVariables))

noncomputable def Specs.qry.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL total : Int,
ALL nvals : Int,
ALL bit_l : (List Int),
ALL m : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((bit, i) : Int × Int) =>
  (“ (1 <= nvals) ” &&
  “ ((nvals + 1) <= total) ” &&
  “ (total <= 400001) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nvals) ” &&
  “ (((@Zlength Int) (bit_l)) = total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-1000000000) <= (Znth k bit_l (0 : Int))) ∧ ((Znth k bit_l (0 : Int)) <= 1000000000))) ” &&
  “ (MaxBitRep m bit_l nvals) ”
  &&  (intArray.full bit total bit_l)))
(fun ((bit, i) : Int × Int) (retval : Int) =>
  (“ (retval = (RangeMax (m) (1) ((i + 1)))) ” &&
  “ ((-1000000000) <= retval) ” &&
  “ (retval <= 1000000000) ”
  &&  (intArray.full bit total bit_l))) F)

noncomputable def FnPtrSpec.qry.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "qry" ) ) (Specs.qry.default (programVariables := programVariables))

noncomputable def Specs.upd.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL total : Int,
ALL bit_l : (List Int),
ALL m : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((bit, (nvals, (i, v))) : Int × Int × Int × Int) =>
  (“ (1 <= nvals) ” &&
  “ ((nvals + 1) <= total) ” &&
  “ (total <= 400001) ” &&
  “ (1 <= i) ” &&
  “ (i <= nvals) ” &&
  “ ((-1000000000) <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (((@Zlength Int) (bit_l)) = total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-1000000000) <= (Znth k bit_l (0 : Int))) ∧ ((Znth k bit_l (0 : Int)) <= 1000000000))) ” &&
  “ (MaxBitRep m bit_l nvals) ”
  &&  (intArray.full bit total bit_l)))
(fun ((bit, (nvals, (i, v))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX bit_l1 : (List Int),
  “ (((@Zlength Int) (bit_l1)) = total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-1000000000) <= (Znth k bit_l1 (0 : Int))) ∧ ((Znth k bit_l1 (0 : Int)) <= 1000000000))) ” &&
  “ (MaxBitRep (MaxBitInsert (m) (i) (v)) bit_l1 nvals) ”
  &&  (intArray.full bit total bit_l1))) F)

noncomputable def FnPtrSpec.upd.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "upd" ) ) (Specs.upd.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program_spec
