import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P044_837C_two_seals_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.solver.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL __default : (Int × Int),
ALL paper : (Int × Int),
ALL seals : (List (Int × Int)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, (y, (n, (a, b)))) : Int × Int × Int × Int × Int) =>
  (EX xs_spec : (List Int), EX ys_spec : (List Int),
  “ (1 <= ((@Prod.fst Int Int) (paper))) ” &&
  “ (((@Prod.fst Int Int) (paper)) <= 100) ” &&
  “ (1 <= ((@Prod.snd Int Int) (paper))) ” &&
  “ (((@Prod.snd Int Int) (paper)) <= 100) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ (((@Prod.fst Int Int) ((Znth i seals __default))) <= 100)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i seals __default))))) ∧ (((@Prod.snd Int Int) ((Znth i seals __default))) <= 100))) ” &&
  “ (((@Prod.fst Int Int) (paper)) = a) ” &&
  “ (((@Prod.snd Int Int) (paper)) = b) ” &&
  “ (n = ((@Zlength (Int × Int)) (seals))) ” &&
  “ (((@Zlength Int) (xs_spec)) = n) ” &&
  “ (((@Zlength Int) (ys_spec)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i xs_spec (0 : Int)) = ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ ((Znth i ys_spec (0 : Int)) = ((@Prod.snd Int Int) ((Znth i seals __default)))))) ”
  &&  (intArray.full x n xs_spec)
  ** (intArray.full y n ys_spec)))
(fun ((x, (y, (n, (a, b)))) : Int × Int × Int × Int × Int) (retval : Int) =>
  (EX xs_spec_2 : (List Int), EX ys_spec_2 : (List Int),
  “ (Spec paper seals retval) ” &&
  “ (((@Zlength Int) (xs_spec_2)) = n) ” &&
  “ (((@Zlength Int) (ys_spec_2)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i xs_spec_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth i seals __default)))) ∧ ((Znth i ys_spec_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth i seals __default)))))) ”
  &&  (intArray.full x n xs_spec_2)
  ** (intArray.full y n ys_spec_2))) F)

noncomputable def FnPtrSpec.solver.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "solver" ) ) (Specs.solver.default (programVariables := programVariables))

noncomputable def Specs.fits.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((w1, (h1, (w2, (h2, (a, b))))) : Int × Int × Int × Int × Int × Int) =>
  (“ (1 <= w1) ” &&
  “ (w1 <= 100) ” &&
  “ (1 <= h1) ” &&
  “ (h1 <= 100) ” &&
  “ (1 <= w2) ” &&
  “ (w2 <= 100) ” &&
  “ (1 <= h2) ” &&
  “ (h2 <= 100) ” &&
  “ (1 <= a) ” &&
  “ (a <= 100) ” &&
  “ (1 <= b) ” &&
  “ (b <= 100) ”
  &&  emp))
(fun ((w1, (h1, (w2, (h2, (a, b))))) : Int × Int × Int × Int × Int × Int) (retval : Int) =>
  ((“ (retval = (0 : Int)) ” &&
  “ ¬((FitsDims w1 h1 w2 h2 a b)) ”
  &&  emp)
  ||
  (“ (retval = 1) ” &&
  “ (FitsDims w1 h1 w2 h2 a b) ”
  &&  emp))) F)

noncomputable def FnPtrSpec.fits.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "fits" ) ) (Specs.fits.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_c_program_spec
