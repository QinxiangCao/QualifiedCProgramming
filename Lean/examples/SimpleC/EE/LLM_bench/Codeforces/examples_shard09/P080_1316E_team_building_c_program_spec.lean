import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program
open CF09P080
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P080_1316E_team_building_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL __default : (List Int),
ALL aud : (List Int),
ALL skill : (List (List Int)),
ALL order_values : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic (CT_int Signed I64)))
(fun ((audience, (order, (s, (n, (p, (k, (dp, ndp))))))) : Int × Int × Int × Int × Int × Int × Int × Int) =>
  (“ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i aud (0 : Int))) ∧ ((Znth i aud (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ (Pre k aud skill) ” &&
  “ (n = ((@Zlength Int) (aud))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((Znth i order_values (0 : Int)) = i)) ”
  &&  (int64Array.full audience n aud)
  ** (intArray.full order n order_values)
  ** (int64Array.full s (n * p) (List.flatten (skill)))
  ** (int64Array.full_shape dp 128)
  ** (int64Array.full_shape ndp 128)))
(fun ((audience, (order, (s, (n, (p, (k, (dp, ndp))))))) : Int × Int × Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (EX aud_after : (List Int), EX order_after : (List Int),
  “ (Spec k aud skill retval) ” &&
  “ (((@Zlength Int) (aud_after)) = n) ” &&
  “ (((@Zlength Int) (order_after)) = n) ”
  &&  (int64Array.full audience n aud_after)
  ** (intArray.full order n order_after)
  ** (int64Array.full s (n * p) (List.flatten (skill)))
  ** (int64Array.full_shape dp 128)
  ** (int64Array.full_shape ndp 128))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.sort_people.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL audience_values : (List Int),
ALL order_values : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((audience, (order, n)) : Int × Int × Int) =>
  (“ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (audience_values)) = n) ” &&
  “ (((@Zlength Int) (order_values)) = n) ”
  &&  (int64Array.full audience n audience_values)
  ** (intArray.full order n order_values)))
(fun ((audience, (order, n)) : Int × Int × Int) (_ : Unit) =>
  (EX audience_after : (List Int), EX order_after : (List Int),
  “ (((@Zlength Int) (audience_after)) = n) ” &&
  “ (((@Zlength Int) (order_after)) = n) ” &&
  “ (PeoplePermutation audience_values order_values audience_after order_after) ” &&
  “ (increasing audience_after) ”
  &&  (int64Array.full audience n audience_after)
  ** (intArray.full order n order_after))) F)

noncomputable def FnPtrSpec.sort_people.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "sort_people" ) ) (Specs.sort_people.default (programVariables := programVariables))

noncomputable def Specs.sift_people.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL audience_values : (List Int),
ALL order_values : (List Int),
ALL n : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((audience, (order, (root, hi))) : Int × Int × Int × Int) =>
  (“ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (audience_values)) = n) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ (PeopleHeapOrderedExceptAt audience_values root hi root) ”
  &&  (int64Array.full audience n audience_values)
  ** (intArray.full order n order_values)))
(fun ((audience, (order, (root, hi))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX audience_after : (List Int), EX order_after : (List Int),
  “ (((@Zlength Int) (audience_after)) = n) ” &&
  “ (((@Zlength Int) (order_after)) = n) ” &&
  “ (PeoplePermutation audience_values order_values audience_after order_after) ” &&
  “ (PeopleHeapParentsFrom audience_after root hi) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (audience_after)) = ((@sublist Int) ((hi + 1)) (n) (audience_values))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (order_after)) = ((@sublist Int) ((hi + 1)) (n) (order_values))) ”
  &&  (int64Array.full audience n audience_after)
  ** (intArray.full order n order_after))) F)

noncomputable def FnPtrSpec.sift_people.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "sift_people" ) ) (Specs.sift_people.default (programVariables := programVariables))

noncomputable def Specs.popcount.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Unsigned I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Unsigned I32))], (CT_basic (CT_int Signed I32)))
(fun (v : Int) =>
  (“ ((0 : Int) <= v) ” &&
  “ (v < 128) ”
  &&  emp))
(fun (v : Int) (retval : Int) =>
  (“ (BitCount v retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 7) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.popcount.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "popcount" ) ) (Specs.popcount.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program_spec
