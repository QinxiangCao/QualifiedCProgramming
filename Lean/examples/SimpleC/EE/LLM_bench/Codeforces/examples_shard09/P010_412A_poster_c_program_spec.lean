import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P010_412A_poster_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_array (CT_basic (CT_int Signed I8)) (some 8)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL __default : (List Int),
ALL cursor : Int,
ALL text : (List Int),
ALL out_before : (List (List Int)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_array (CT_basic (CT_int Signed I8)) (some 8)))], (CT_basic (CT_int Signed I32)))
(fun ((s, (n, (k, out))) : Int × Int × Int × Int) =>
  (“ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ (((@Zlength (List Int)) (out_before)) = (3 * n)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8)) ”
  &&  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 out_before)))
(fun ((s, (n, (k, out))) : Int × Int × Int × Int) (retval : Int) =>
  (EX out_spec : (List (Int × Int)), EX out_after : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text out_spec) ” &&
  “ (SolverOutputBridge (3 * n) out_spec retval out_before out_after) ”
  &&  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 out_after))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.write_print.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I8))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL before : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_basic (CT_int Signed I8))], (CT_basic CT_void))
(fun ((dst, ch) : Int × Int) =>
  (“ (((@Zlength Int) (before)) = 8) ”
  &&  (charArray.full dst 8 before)))
(fun ((dst, ch) : Int × Int) (_ : Unit) =>
  (EX after : (List Int),
  “ (((@Zlength Int) (after)) = 8) ” &&
  “ (ActionSlotBridge (PrintAction (ch)) before after) ”
  &&  (charArray.full dst 8 after))) F)

noncomputable def FnPtrSpec.write_print.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "write_print" ) ) (Specs.write_print.default (programVariables := programVariables))

noncomputable def Specs.write_right.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL before : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic CT_void))
(fun (dst : Int) =>
  (“ (((@Zlength Int) (before)) = 8) ”
  &&  (charArray.full dst 8 before)))
(fun (dst : Int) (_ : Unit) =>
  (EX after : (List Int),
  “ (((@Zlength Int) (after)) = 8) ” &&
  “ (ActionSlotBridge RightAction before after) ”
  &&  (charArray.full dst 8 after))) F)

noncomputable def FnPtrSpec.write_right.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "write_right" ) ) (Specs.write_right.default (programVariables := programVariables))

noncomputable def Specs.write_left.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL before : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic CT_void))
(fun (dst : Int) =>
  (“ (((@Zlength Int) (before)) = 8) ”
  &&  (charArray.full dst 8 before)))
(fun (dst : Int) (_ : Unit) =>
  (EX after : (List Int),
  “ (((@Zlength Int) (after)) = 8) ” &&
  “ (ActionSlotBridge LeftAction before after) ”
  &&  (charArray.full dst 8 after))) F)

noncomputable def FnPtrSpec.write_left.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "write_left" ) ) (Specs.write_left.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_c_program_spec
