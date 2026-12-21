import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program
import MonadLib.StateRelMonad.safeexec_lib
import SimpleC.EE.QCP_demos_LLM.int_array_merge_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program
open MonadLib MonadLib.StateRelMonad
open SimpleC.EE.QCP_demos_LLM
open SimpleC.EE.QCP_demos_LLM.int_array_merge_rel_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance int_array_merge_rel_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.mergeSort.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL s1 : (List Int),
ALL X : ((List Int) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((arr, (l, (r, ret@_))) : Int × Int × Int × Int) =>
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (s1)) X) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (intArray.seg arr l (r + 1) s1)
  ** (intArray.seg ret l (r + 1) s1)))
(fun ((arr, (l, (r, ret@_))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX s2 : (List Int), EX s3 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s2)) X) ”
  &&  (intArray.seg arr l (r + 1) s3)
  ** (intArray.seg ret l (r + 1) s2))) F)

noncomputable def FnPtrSpec.mergeSort.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mergeSort" ) ) (Specs.mergeSort.low_level_spec (programVariables := programVariables))

noncomputable def Specs.mergeSort.low_level_spec_aux [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL B : Type,
ALL l0 : (List Int),
ALL c : ((List Int) -> ( MonadLib.StateRelMonad.M  Unit (B))),
ALL X : ((B) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((arr, (l, (r, ret@_))) : Int × Int × Int × Int) =>
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (B)) ((gmergesortrec (l0))) (c)) X) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (intArray.seg arr l (r + 1) l0)
  ** (intArray.seg ret l (r + 1) l0)))
(fun ((arr, (l, (r, ret@_))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX l1 : (List Int), EX l2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (B))) (c) (l1)) X) ”
  &&  (intArray.seg arr l (r + 1) l2)
  ** (intArray.seg ret l (r + 1) l1))) F)

noncomputable def FnPtrSpec.mergeSort.low_level_spec_aux [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mergeSort" ) ) (Specs.mergeSort.low_level_spec_aux (programVariables := programVariables))

noncomputable def Specs.merge.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL s1 : (List Int),
ALL s2 : (List Int),
ALL l0 : (List Int),
ALL X : ((List Int) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((arr, (p, (q, (r, ret@_)))) : Int × Int × Int × Int × Int) =>
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (s1) (s2)) X) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= q) ” &&
  “ (q < r) ” &&
  “ ((r + 1) <= INT_MAX) ”
  &&  (intArray.seg arr p (q + 1) s1)
  ** (intArray.seg arr (q + 1) (r + 1) s2)
  ** (intArray.seg ret p (r + 1) l0)))
(fun ((arr, (p, (q, (r, ret@_)))) : Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX s3 : (List Int), EX l1 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s3)) X) ”
  &&  (intArray.seg arr p (r + 1) l1)
  ** (intArray.seg ret p (r + 1) s3))) F)

noncomputable def FnPtrSpec.merge.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "merge" ) ) (Specs.merge.default (programVariables := programVariables))

end SimpleC.EE.QCP_demos_human.int_array_merge_rel_c_program_spec
