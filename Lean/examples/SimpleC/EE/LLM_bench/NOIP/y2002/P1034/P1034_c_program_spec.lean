import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program
import SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program
open SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P1034_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.P1034.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
ALL ys : (List Int),
ALL tags : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, (y, (labels, (n, k)))) : Int × Int × Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)))
(fun ((x, (y, (labels, (n, k)))) : Int × Int × Int × Int × Int) (retval : Int) =>
  (“ ( SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib.Spec  xs ys k retval) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags))) F)

noncomputable def FnPtrSpec.P1034.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "P1034" ) ) (Specs.P1034.default (programVariables := programVariables))

noncomputable def Specs.p1034_search.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
ALL ys : (List Int),
ALL tags : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, (y, (labels, (n, (k, (pos, best)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= n) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 250001) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((0 : Int)) (pos) (tags))) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (k)) ((@sublist Int) ((0 : Int)) (pos) (tags))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)))
(fun ((x, (y, (labels, (n, (k, (pos, best)))))) : Int × Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (AssignmentMinimum xs ys tags pos k k best retval) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags))) F)

noncomputable def FnPtrSpec.p1034_search.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "p1034_search" ) ) (Specs.p1034_search.default (programVariables := programVariables))

noncomputable def Specs.p1034_evaluate.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL xs : (List Int),
ALL ys : (List Int),
ALL tags : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, (y, (labels, (n, (len, k))))) : Int × Int × Int × Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 4) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) xs) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) xs) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ys) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) ys) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags)))
(fun ((x, (y, (labels, (n, (len, k))))) : Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (AssignmentEvaluation xs ys tags len k retval) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full labels n tags))) F)

noncomputable def FnPtrSpec.p1034_evaluate.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "p1034_evaluate" ) ) (Specs.p1034_evaluate.default (programVariables := programVariables))

noncomputable def Specs.p1034_bound.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL coords : (List Int),
ALL tags : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((a, (labels, (n, (len, (group, lower))))) : Int × Int × Int × Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= group) ” &&
  “ (group < 4) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= 1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) coords) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (500)) coords) ”
  &&  (intArray.full a n coords)
  ** (intArray.full labels n tags)))
(fun ((a, (labels, (n, (len, (group, lower))))) : Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (GroupBound coords tags len group lower retval) ”
  &&  (intArray.full a n coords)
  ** (intArray.full labels n tags))) F)

noncomputable def FnPtrSpec.p1034_bound.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "p1034_bound" ) ) (Specs.p1034_bound.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_c_program_spec
