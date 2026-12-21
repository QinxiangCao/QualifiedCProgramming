import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program
import SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program
open SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P1018_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.P1018.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL input : (List Int),
ALL initialAnswer : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((digits, (n, (k, (dp, (candidate, answer))))) : Int × Int × Int × Int × Int × Int) =>
  (“ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ”
  &&  (intArray.full digits n input)
  ** (intArray.full_shape dp 13120)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)))
(fun ((digits, (n, (k, (dp, (candidate, answer))))) : Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX out : (List Int),
  “ (MaximumProduct input (k + 1) n (BigValue (out))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) out) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) out) ”
  &&  (intArray.full digits n input)
  ** (intArray.full_shape dp 13120)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 out))) F)

noncomputable def FnPtrSpec.P1018.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "P1018" ) ) (Specs.P1018.default (programVariables := programVariables))

noncomputable def Specs.greater_big.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL la : (List Int),
ALL lb : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((a, b) : Int × Int) =>
  (“ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) la) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) lb) ”
  &&  (intArray.full a 40 la)
  ** (intArray.full b 40 lb)))
(fun ((a, b) : Int × Int) (retval : Int) =>
  ((“ (retval = (0 : Int)) ” &&
  “ ((BigValue (la)) <= (BigValue (lb))) ”
  &&  (intArray.full a 40 la)
  ** (intArray.full b 40 lb))
  ||
  (“ (retval = 1) ” &&
  “ ((BigValue (la)) > (BigValue (lb))) ”
  &&  (intArray.full a 40 la)
  ** (intArray.full b 40 lb)))) F)

noncomputable def FnPtrSpec.greater_big.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "greater_big" ) ) (Specs.greater_big.default (programVariables := programVariables))

noncomputable def Specs.append_product.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL input : (List Int),
ALL fac : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((value, (factor, digit)) : Int × Int × Int) =>
  (“ ((0 : Int) <= digit) ” &&
  “ (digit <= 9) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) fac) ”
  &&  (intArray.full value 40 input)
  ** (intArray.full factor 40 fac)))
(fun ((value, (factor, digit)) : Int × Int × Int) (_ : Unit) =>
  (EX out : (List Int),
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) out) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) out) ” &&
  “ ((BigValue (out)) = (Z.rem ((10 * (BigValue (input))) + (digit * (BigValue (fac)))) (Z.pow (10) (40)))) ”
  &&  (intArray.full value 40 out)
  ** (intArray.full factor 40 fac))) F)

noncomputable def FnPtrSpec.append_product.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "append_product" ) ) (Specs.append_product.default (programVariables := programVariables))

noncomputable def Specs.copy_big.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL input : (List Int),
ALL old : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((dst, src) : Int × Int) =>
  ((intArray.full dst 40 old)
  ** (intArray.full src 40 input)))
(fun ((dst, src) : Int × Int) (_ : Unit) =>
  ((intArray.full dst 40 input)
  ** (intArray.full src 40 input))) F)

noncomputable def FnPtrSpec.copy_big.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "copy_big" ) ) (Specs.copy_big.default (programVariables := programVariables))

noncomputable def Specs.clear_big.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun (a : Int) =>
  ((intArray.full_shape a 40)))
(fun (a : Int) (_ : Unit) =>
  (EX out : (List Int),
  “ ((@Forall Int) ( Eq  ((0 : Int))) out) ”
  &&  (intArray.full a 40 out))) F)

noncomputable def FnPtrSpec.clear_big.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "clear_big" ) ) (Specs.clear_big.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program_spec
