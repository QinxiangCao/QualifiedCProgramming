import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_tutorial.float_c_program

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.float_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_tutorial.float_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance float_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.double_ge_branch.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_double), (CT_basic CT_double)], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_double), (CT_basic CT_double)], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : fp64 × fp64) =>
  (“ (fp64_isFinite x) ” &&
  “ (fp64_isFinite y) ”
  &&  emp))
(fun ((x, y) : fp64 × fp64) (retval : Int) =>
  ((“ (fp64_ge x y) ” &&
  “ (retval = 1) ”
  &&  emp)
  ||
  (“ (fp64_lt x y) ” &&
  “ (retval = (0 : Int)) ”
  &&  emp))) F)

noncomputable def FnPtrSpec.double_ge_branch.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_ge_branch" ) ) (Specs.double_ge_branch.default (programVariables := programVariables))

noncomputable def Specs.double_eq_branch.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_double), (CT_basic CT_double)], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_double), (CT_basic CT_double)], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : fp64 × fp64) =>
  (“ (fp64_isFinite x) ” &&
  “ (fp64_isFinite y) ”
  &&  emp))
(fun ((x, y) : fp64 × fp64) (retval : Int) =>
  ((“ (fp64_eq x y) ” &&
  “ (retval = 1) ”
  &&  emp)
  ||
  (“ (fp64_ne x y) ” &&
  “ (retval = (0 : Int)) ”
  &&  emp))) F)

noncomputable def FnPtrSpec.double_eq_branch.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_eq_branch" ) ) (Specs.double_eq_branch.default (programVariables := programVariables))

noncomputable def Specs.float_ne_branch.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float), (CT_basic CT_float)], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float), (CT_basic CT_float)], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : fp32 × fp32) =>
  (“ (fp32_isFinite x) ” &&
  “ (fp32_isFinite y) ”
  &&  emp))
(fun ((x, y) : fp32 × fp32) (retval : Int) =>
  ((“ (fp32_ne x y) ” &&
  “ (retval = 1) ”
  &&  emp)
  ||
  (“ (fp32_eq x y) ” &&
  “ (retval = (0 : Int)) ”
  &&  emp))) F)

noncomputable def FnPtrSpec.float_ne_branch.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_ne_branch" ) ) (Specs.float_ne_branch.default (programVariables := programVariables))

noncomputable def Specs.float_lt_branch.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float), (CT_basic CT_float)], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float), (CT_basic CT_float)], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : fp32 × fp32) =>
  (“ (fp32_isFinite x) ” &&
  “ (fp32_isFinite y) ”
  &&  emp))
(fun ((x, y) : fp32 × fp32) (retval : Int) =>
  ((“ (fp32_lt x y) ” &&
  “ (retval = 1) ”
  &&  emp)
  ||
  (“ (fp32_ge x y) ” &&
  “ (retval = (0 : Int)) ”
  &&  emp))) F)

noncomputable def FnPtrSpec.float_lt_branch.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_lt_branch" ) ) (Specs.float_lt_branch.default (programVariables := programVariables))

noncomputable def Specs.float_neg_involution_branch.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float)], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float)], (CT_basic (CT_int Signed I32)))
(fun (x : fp32) =>
  (“ (fp32_isFinite x) ” &&
  “ (fp32_isFinite (fp32_neg (x))) ” &&
  “ (fp32_isFinite (fp32_neg ((fp32_neg (x))))) ”
  &&  emp))
(fun (x : fp32) (retval : Int) =>
  (“ (retval = 1) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_neg_involution_branch.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_neg_involution_branch" ) ) (Specs.float_neg_involution_branch.default (programVariables := programVariables))

noncomputable def Specs.double_div_self_one_branch.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_double)], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_double)], (CT_basic (CT_int Signed I32)))
(fun (x : fp64) =>
  (“ (fp64_isFinite x) ” &&
  “ (fp64_ne x (fp64_of_real (0.0))) ” &&
  “ (fp64_isFinite (fp64_div (x) (x))) ”
  &&  emp))
(fun (x : fp64) (retval : Int) =>
  (“ (retval = 1) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.double_div_self_one_branch.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_div_self_one_branch" ) ) (Specs.double_div_self_one_branch.default (programVariables := programVariables))

noncomputable def Specs.float_sub_self_zero_branch.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float)], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float)], (CT_basic (CT_int Signed I32)))
(fun (x : fp32) =>
  (“ (fp32_isFinite x) ” &&
  “ (fp32_isFinite (fp32_sub (x) (x))) ”
  &&  emp))
(fun (x : fp32) (retval : Int) =>
  (“ (retval = 1) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_sub_self_zero_branch.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_sub_self_zero_branch" ) ) (Specs.float_sub_self_zero_branch.default (programVariables := programVariables))

noncomputable def Specs.double_literal_div_exact.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_basic CT_double)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_basic CT_double))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : fp64) =>
  (“ (retval = (fp64_of_real (3.0))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.double_literal_div_exact.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_literal_div_exact" ) ) (Specs.double_literal_div_exact.default (programVariables := programVariables))

noncomputable def Specs.float_literal_mul_exact.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_basic CT_float))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : fp32) =>
  (“ (retval = (fp32_of_real (3.0))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_literal_mul_exact.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_literal_mul_exact" ) ) (Specs.float_literal_mul_exact.default (programVariables := programVariables))

noncomputable def Specs.double_mul_add_chain.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_double), (CT_basic CT_double), (CT_basic CT_double)], (CT_basic CT_double)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_double), (CT_basic CT_double), (CT_basic CT_double)], (CT_basic CT_double))
(fun ((x, (y, z)) : fp64 × fp64 × fp64) =>
  (“ (fp64_isFinite x) ” &&
  “ (fp64_isFinite y) ” &&
  “ (fp64_isFinite z) ” &&
  “ (fp64_isFinite (fp64_mul (x) (y))) ” &&
  “ (fp64_isFinite (fp64_add ((fp64_mul (x) (y))) (z))) ”
  &&  emp))
(fun ((x, (y, z)) : fp64 × fp64 × fp64) (retval : fp64) =>
  (“ (retval = (fp64_add ((fp64_mul (x) (y))) (z))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.double_mul_add_chain.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_mul_add_chain" ) ) (Specs.double_mul_add_chain.default (programVariables := programVariables))

noncomputable def Specs.float_add_sub_chain.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float), (CT_basic CT_float), (CT_basic CT_float)], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float), (CT_basic CT_float), (CT_basic CT_float)], (CT_basic CT_float))
(fun ((x, (y, z)) : fp32 × fp32 × fp32) =>
  (“ (fp32_isFinite x) ” &&
  “ (fp32_isFinite y) ” &&
  “ (fp32_isFinite z) ” &&
  “ (fp32_isFinite (fp32_add (x) (y))) ” &&
  “ (fp32_isFinite (fp32_sub ((fp32_add (x) (y))) (z))) ”
  &&  emp))
(fun ((x, (y, z)) : fp32 × fp32 × fp32) (retval : fp32) =>
  (“ (retval = (fp32_sub ((fp32_add (x) (y))) (z))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_add_sub_chain.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_add_sub_chain" ) ) (Specs.float_add_sub_chain.default (programVariables := programVariables))

noncomputable def Specs.double_mixed_expression.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_double), (CT_basic CT_double)], (CT_basic CT_double)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_double), (CT_basic CT_double)], (CT_basic CT_double))
(fun ((x, y) : fp64 × fp64) =>
  (“ (fp64_isFinite x) ” &&
  “ (fp64_isFinite y) ” &&
  “ (fp64_isFinite (fp64_add (x) (y))) ” &&
  “ (fp64_isFinite (fp64_sub (x) (y))) ” &&
  “ (fp64_isFinite (fp64_mul ((fp64_add (x) (y))) ((fp64_sub (x) (y))))) ”
  &&  emp))
(fun ((x, y) : fp64 × fp64) (retval : fp64) =>
  (“ (retval = (fp64_mul ((fp64_add (x) (y))) ((fp64_sub (x) (y))))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.double_mixed_expression.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_mixed_expression" ) ) (Specs.double_mixed_expression.default (programVariables := programVariables))

noncomputable def Specs.float_mixed_expression.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float), (CT_basic CT_float)], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float), (CT_basic CT_float)], (CT_basic CT_float))
(fun ((x, y) : fp32 × fp32) =>
  (“ (fp32_isFinite x) ” &&
  “ (fp32_isFinite y) ” &&
  “ (fp32_isFinite (fp32_mul ((fp32_add (x) (y))) ((fp32_sub (x) (y))))) ”
  &&  emp))
(fun ((x, y) : fp32 × fp32) (retval : fp32) =>
  (“ (retval = (fp32_mul ((fp32_add (x) (y))) ((fp32_sub (x) (y))))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_mixed_expression.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_mixed_expression" ) ) (Specs.float_mixed_expression.default (programVariables := programVariables))

noncomputable def Specs.double_div.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_double), (CT_basic CT_double)], (CT_basic CT_double)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_double), (CT_basic CT_double)], (CT_basic CT_double))
(fun ((x, y) : fp64 × fp64) =>
  (“ (fp64_isFinite x) ” &&
  “ (fp64_isFinite y) ” &&
  “ (fp64_ne y (fp64_of_real (0.0))) ” &&
  “ (fp64_isFinite (fp64_div (x) (y))) ”
  &&  emp))
(fun ((x, y) : fp64 × fp64) (retval : fp64) =>
  (“ (retval = (fp64_div (x) (y))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.double_div.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_div" ) ) (Specs.double_div.default (programVariables := programVariables))

noncomputable def Specs.float_div.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float), (CT_basic CT_float)], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float), (CT_basic CT_float)], (CT_basic CT_float))
(fun ((x, y) : fp32 × fp32) =>
  (“ (fp32_isFinite x) ” &&
  “ (fp32_isFinite y) ” &&
  “ (fp32_ne y (fp32_of_real (0.0))) ” &&
  “ (fp32_isFinite (fp32_div (x) (y))) ”
  &&  emp))
(fun ((x, y) : fp32 × fp32) (retval : fp32) =>
  (“ (retval = (fp32_div (x) (y))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_div.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_div" ) ) (Specs.float_div.default (programVariables := programVariables))

noncomputable def Specs.double_mul.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_double), (CT_basic CT_double)], (CT_basic CT_double)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_double), (CT_basic CT_double)], (CT_basic CT_double))
(fun ((x, y) : fp64 × fp64) =>
  (“ (fp64_isFinite x) ” &&
  “ (fp64_isFinite y) ” &&
  “ (fp64_isFinite (fp64_mul (x) (y))) ”
  &&  emp))
(fun ((x, y) : fp64 × fp64) (retval : fp64) =>
  (“ (retval = (fp64_mul (x) (y))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.double_mul.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_mul" ) ) (Specs.double_mul.default (programVariables := programVariables))

noncomputable def Specs.float_mul.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float), (CT_basic CT_float)], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float), (CT_basic CT_float)], (CT_basic CT_float))
(fun ((x, y) : fp32 × fp32) =>
  (“ (fp32_isFinite x) ” &&
  “ (fp32_isFinite y) ” &&
  “ (fp32_isFinite (fp32_mul (x) (y))) ”
  &&  emp))
(fun ((x, y) : fp32 × fp32) (retval : fp32) =>
  (“ (retval = (fp32_mul (x) (y))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_mul.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_mul" ) ) (Specs.float_mul.default (programVariables := programVariables))

noncomputable def Specs.double_sub.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_double), (CT_basic CT_double)], (CT_basic CT_double)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_double), (CT_basic CT_double)], (CT_basic CT_double))
(fun ((x, y) : fp64 × fp64) =>
  (“ (fp64_isFinite x) ” &&
  “ (fp64_isFinite y) ” &&
  “ (fp64_isFinite (fp64_sub (x) (y))) ”
  &&  emp))
(fun ((x, y) : fp64 × fp64) (retval : fp64) =>
  (“ (retval = (fp64_sub (x) (y))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.double_sub.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_sub" ) ) (Specs.double_sub.default (programVariables := programVariables))

noncomputable def Specs.float_sub.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float), (CT_basic CT_float)], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float), (CT_basic CT_float)], (CT_basic CT_float))
(fun ((x, y) : fp32 × fp32) =>
  (“ (fp32_isFinite x) ” &&
  “ (fp32_isFinite y) ” &&
  “ (fp32_isFinite (fp32_sub (x) (y))) ”
  &&  emp))
(fun ((x, y) : fp32 × fp32) (retval : fp32) =>
  (“ (retval = (fp32_sub (x) (y))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_sub.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_sub" ) ) (Specs.float_sub.default (programVariables := programVariables))

noncomputable def Specs.double_neg.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_double)], (CT_basic CT_double)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_double)], (CT_basic CT_double))
(fun (x : fp64) =>
  (“ (fp64_isFinite x) ”
  &&  emp))
(fun (x : fp64) (retval : fp64) =>
  (“ (retval = (fp64_neg (x))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.double_neg.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_neg" ) ) (Specs.double_neg.default (programVariables := programVariables))

noncomputable def Specs.float_neg.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float)], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float)], (CT_basic CT_float))
(fun (x : fp32) =>
  (“ (fp32_isFinite x) ”
  &&  emp))
(fun (x : fp32) (retval : fp32) =>
  (“ (retval = (fp32_neg (x))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_neg.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_neg" ) ) (Specs.float_neg.default (programVariables := programVariables))

noncomputable def Specs.double_literal_arithmetic.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_basic CT_double)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_basic CT_double))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : fp64) =>
  (“ (retval = (fp64_div ((fp64_mul ((fp64_add ((fp64_of_real (1.0))) ((fp64_of_real (2.0))))) ((fp64_sub ((fp64_of_real (3.0))) ((fp64_of_real (4.0))))))) ((fp64_of_real (5.0))))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.double_literal_arithmetic.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_literal_arithmetic" ) ) (Specs.double_literal_arithmetic.default (programVariables := programVariables))

noncomputable def Specs.float_literal_arithmetic.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_basic CT_float))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : fp32) =>
  (“ (retval = (fp32_div ((fp32_mul ((fp32_add ((fp32_of_real (1.0))) ((fp32_of_real (2.0))))) ((fp32_sub ((fp32_of_real (3.0))) ((fp32_of_real (4.0))))))) ((fp32_of_real (5.0))))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_literal_arithmetic.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_literal_arithmetic" ) ) (Specs.float_literal_arithmetic.default (programVariables := programVariables))

noncomputable def Specs.double_add_literal.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_double)], (CT_basic CT_double)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_double)], (CT_basic CT_double))
(fun (x : fp64) =>
  (“ (fp64_isFinite x) ” &&
  “ (x < (DBL_MAX - (fp64_of_real (1.0)))) ”
  &&  emp))
(fun (x : fp64) (retval : fp64) =>
  (“ (retval = (fp64_add (x) ((fp64_of_real (1.0))))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.double_add_literal.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_add_literal" ) ) (Specs.double_add_literal.default (programVariables := programVariables))

noncomputable def Specs.float_add_int_literal.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float)], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float)], (CT_basic CT_float))
(fun (x : fp32) =>
  (“ (fp32_isFinite x) ” &&
  “ (x < (FLT_MAX - (fp32_of_real (1.0)))) ”
  &&  emp))
(fun (x : fp32) (retval : fp32) =>
  (“ (retval = (fp32_add (x) ((fp32_of_real (1.0))))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_add_int_literal.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_add_int_literal" ) ) (Specs.float_add_int_literal.default (programVariables := programVariables))

noncomputable def Specs.float_add_literal.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float)], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float)], (CT_basic CT_float))
(fun (x : fp32) =>
  (“ (fp32_isFinite x) ” &&
  “ (x < (FLT_MAX - (fp32_of_real (1.0)))) ”
  &&  emp))
(fun (x : fp32) (retval : fp32) =>
  (“ (retval = (fp32_add (x) ((fp32_of_real (1.0))))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_add_literal.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_add_literal" ) ) (Specs.float_add_literal.default (programVariables := programVariables))

noncomputable def Specs.double_literal_addition.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_basic CT_double)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_basic CT_double))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : fp64) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.double_literal_addition.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_literal_addition" ) ) (Specs.double_literal_addition.default (programVariables := programVariables))

noncomputable def Specs.float_literal_addition.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_basic CT_float))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : fp32) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.float_literal_addition.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_literal_addition" ) ) (Specs.float_literal_addition.default (programVariables := programVariables))

noncomputable def Specs.double_literals.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_basic CT_double)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_basic CT_double))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : fp64) =>
  (“ (retval = (fp64_of_real (20.0))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.double_literals.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_literals" ) ) (Specs.double_literals.default (programVariables := programVariables))

noncomputable def Specs.float_literals.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_basic CT_float))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : fp32) =>
  (“ (retval = (fp32_of_real (20.0))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_literals.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_literals" ) ) (Specs.float_literals.default (programVariables := programVariables))

noncomputable def Specs.double_identity.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_double)], (CT_basic CT_double)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_double)], (CT_basic CT_double))
(fun (x : fp64) =>
  (TT && emp ))
(fun (x : fp64) (retval : fp64) =>
  (“ (retval = x) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.double_identity.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "double_identity" ) ) (Specs.double_identity.default (programVariables := programVariables))

noncomputable def Specs.float_one.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_basic CT_float))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : fp32) =>
  (“ (retval = (fp32_of_real (1.0))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_one.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_one" ) ) (Specs.float_one.default (programVariables := programVariables))

noncomputable def Specs.int_to_float.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32))], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32))], (CT_basic CT_float))
(fun (x : Int) =>
  (“ (x >= (0 : Int)) ” &&
  “ (x <= 16777216) ”
  &&  emp))
(fun (x : Int) (retval : fp32) =>
  (“ (retval = (Z_to_fp32 (x))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.int_to_float.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "int_to_float" ) ) (Specs.int_to_float.default (programVariables := programVariables))

noncomputable def Specs.float_one_from_int.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_basic CT_float))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : fp32) =>
  (“ (retval = (fp32_of_real (1.0))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_one_from_int.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_one_from_int" ) ) (Specs.float_one_from_int.default (programVariables := programVariables))

noncomputable def Specs.float_identity.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float)], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float)], (CT_basic CT_float))
(fun (x : fp32) =>
  (TT && emp ))
(fun (x : fp32) (retval : fp32) =>
  (“ (retval = x) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.float_identity.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "float_identity" ) ) (Specs.float_identity.default (programVariables := programVariables))

end SimpleC.EE.QCP_demos_tutorial.float_c_program_spec
