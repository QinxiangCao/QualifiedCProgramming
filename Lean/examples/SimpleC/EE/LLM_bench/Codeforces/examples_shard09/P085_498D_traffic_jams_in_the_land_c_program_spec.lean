import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P085_498D_traffic_jams_in_the_land_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL periods : (List Int),
ALL kinds : (List Int),
ALL xs : (List Int),
ALL ys : (List Int),
ALL queries : (List ((Int × Int) × Int)),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((n, (a, (q, (type, (qx, (qy, out)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (periods))) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (q = ((@Zlength Int) (kinds))) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i periods (0 : Int))) ∧ ((Znth i periods (0 : Int)) <= 6))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((@Znth ((Int × Int) × Int)) (i) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i kinds (0 : Int))) ((Znth i xs (0 : Int))))) ((Znth i ys (0 : Int)))))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((((Znth i kinds (0 : Int)) = 65) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) < (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth i kinds (0 : Int)) = 67) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) <= n)) ∧ (2 <= (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= 6)))) ”
  &&  (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.undef_full out q)
  ** (intArray.undef_seg ( &( "a_" ) ) 1 (n + 1))
  ** (intArray2.undef_full ( &( "seg" ) ) 400020 60)))
(fun ((n, (a, (q, (type, (qx, (qy, out)))))) : Int × Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (EX answers : (List Int), EX cells : (List (List (Option Int))),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib.Spec  periods queries answers) ” &&
  “ (retval = ((@Zlength Int) (answers))) ” &&
  “ (((@Zlength (List (Option Int))) (cells)) = 400020) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < 400020)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (cells) ((@List.nil (Option Int)))))) = 60)) ”
  &&  (intArray.seg a 1 (n + 1) periods)
  ** (charArray.full type q kinds)
  ** (intArray.full qx q xs)
  ** (intArray.full qy q ys)
  ** (intArray.full out retval answers)
  ** (intArray.undef_seg out retval q)
  ** (intArray.seg_shape ( &( "a_" ) ) 1 (n + 1))
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.query.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cells : (List (List (Option Int))),
ALL arr : (List Int),
ALL n : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((v, (lo, (hi, (ql, (qr, t))))) : Int × Int × Int × Int × Int × Int) =>
  (“ (NodeFits v lo hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * ((hi - lo) + 1))) <= 400000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr v lo hi) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)))
(fun ((v, (lo, (hi, (ql, (qr, t))))) : Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= retval) ” &&
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells))) F)

noncomputable def FnPtrSpec.query.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "query" ) ) (Specs.query.default (programVariables := programVariables))

noncomputable def Specs.update.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cells : (List (List (Option Int))),
ALL arr : (List Int),
ALL n : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((v, (lo, (hi, pos))) : Int × Int × Int × Int) =>
  (“ (NodeFits v lo hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (lo <= pos) ” &&
  “ (pos <= hi) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeStaleAt cells arr v lo hi pos) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)))
(fun ((v, (lo, (hi, pos))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX cells1 : (List (List (Option Int))),
  “ (CellsShaped cells1) ” &&
  “ (TreeOK cells1 arr v lo hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells1) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1))) F)

noncomputable def FnPtrSpec.update.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "update" ) ) (Specs.update.default (programVariables := programVariables))

noncomputable def Specs.build.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cells : (List (List (Option Int))),
ALL arr : (List Int),
ALL n : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((v, (lo, hi)) : Int × Int × Int) =>
  (“ (NodeFits v lo hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)))
(fun ((v, (lo, hi)) : Int × Int × Int) (_ : Unit) =>
  (EX cells1 : (List (List (Option Int))),
  “ (CellsShaped cells1) ” &&
  “ (TreeOK cells1 arr v lo hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells1) ”
  &&  (intArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1))) F)

noncomputable def FnPtrSpec.build.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "build" ) ) (Specs.build.default (programVariables := programVariables))

noncomputable def Specs.pull.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL cells : (List (List (Option Int))),
ALL arr : (List Int),
ALL lo : Int,
ALL mid : Int,
ALL hi : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun (v : Int) =>
  (“ (1 <= v) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid < hi) ” &&
  “ (hi <= ((@Zlength Int) (arr))) ” &&
  “ (((@Zlength Int) (arr)) <= 100000) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (RowIs cells (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (RowIs cells ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ”
  &&  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)))
(fun (v : Int) (_ : Unit) =>
  (EX cells1 : (List (List (Option Int))),
  “ (CellsShaped cells1) ” &&
  “ (RowIs cells1 v (NodeSlice (arr) (lo) (hi))) ” &&
  “ (RowsAgreeExcept v cells cells1) ”
  &&  (intArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1))) F)

noncomputable def FnPtrSpec.pull.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pull" ) ) (Specs.pull.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program_spec
