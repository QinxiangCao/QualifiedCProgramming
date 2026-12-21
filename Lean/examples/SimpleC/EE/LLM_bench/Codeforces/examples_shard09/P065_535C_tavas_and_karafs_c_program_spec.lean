import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P065_535C_tavas_and_karafs_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL __default : ((Int × Int) × Int),
ALL queries : (List ((Int × Int) × Int)),
ALL left_limits : (List Int),
ALL times : (List Int),
ALL maxima : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_pointer (CT_basic (CT_int Signed I64))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I64)))], (CT_basic CT_void))
(fun ((A, (B, (ql, (qt, (qm, (n, out)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((((1 <= ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ (((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ (((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))) <= 1000000)) ∧ (1 <= ((@Prod.snd (Int × Int) Int) ((Znth i queries __default))))) ∧ (((@Prod.snd (Int × Int) Int) ((Znth i queries __default))) <= 1000000))) ” &&
  “ (n = ((@Zlength ((Int × Int) × Int)) (queries))) ” &&
  “ (((@Zlength Int) (left_limits)) = n) ” &&
  “ (((@Zlength Int) (times)) = n) ” &&
  “ (((@Zlength Int) (maxima)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((Znth i left_limits (0 : Int)) = ((@Prod.fst Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default)))))) ∧ ((Znth i times (0 : Int)) = ((@Prod.snd Int Int) (((@Prod.fst (Int × Int) Int) ((Znth i queries __default))))))) ∧ ((Znth i maxima (0 : Int)) = ((@Prod.snd (Int × Int) Int) ((Znth i queries __default)))))) ”
  &&  (int64Array.full ql n left_limits)
  ** (int64Array.full qt n times)
  ** (int64Array.full qm n maxima)
  ** (int64Array.full_shape out n)))
(fun ((A, (B, (ql, (qt, (qm, (n, out)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX result : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib.Spec  A B queries result) ”
  &&  (int64Array.full ql n left_limits)
  ** (int64Array.full qt n times)
  ** (int64Array.full qm n maxima)
  ** (int64Array.full out n result))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.answer_query.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64)))
(fun ((A, (B, (l, (t, m)))) : Int × Int × Int × Int × Int) =>
  (“ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= 1000000) ” &&
  “ (1 <= t) ” &&
  “ (t <= 1000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000) ”
  &&  emp))
(fun ((A, (B, (l, (t, m)))) : Int × Int × Int × Int × Int) (retval : Int) =>
  (“ ((-1) <= retval) ” &&
  “ (retval <= 2000000) ” &&
  “ (QueryAnswer A B ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) (l) (t))) (m)) retval) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.answer_query.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "answer_query" ) ) (Specs.answer_query.default (programVariables := programVariables))

noncomputable def Specs.range_sum.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64)))
(fun ((A, (B, (l, r))) : Int × Int × Int × Int) =>
  (“ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= 2000000) ”
  &&  emp))
(fun ((A, (B, (l, r))) : Int × Int × Int × Int) (retval : Int) =>
  (“ (retval = (Z.quot ((((A + ((l - 1) * B)) + A) + ((r - 1) * B)) * ((r - l) + 1)) 2)) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.range_sum.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "range_sum" ) ) (Specs.range_sum.default (programVariables := programVariables))

noncomputable def Specs.height.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64)), (CT_basic (CT_int Signed I64))], (CT_basic (CT_int Signed I64)))
(fun ((A, (B, i)) : Int × Int × Int) =>
  (“ (1 <= A) ” &&
  “ (A <= 1000000) ” &&
  “ (1 <= B) ” &&
  “ (B <= 1000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= 2000000) ”
  &&  emp))
(fun ((A, (B, i)) : Int × Int × Int) (retval : Int) =>
  (“ (retval = (A + ((i - 1) * B))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.height.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "height" ) ) (Specs.height.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_c_program_spec
