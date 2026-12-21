import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.kmp_rel_c_program
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.QCP_demos_LLM.kmp_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.kmp_rel_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.kmp_rel_c_program
open MonadLib
open SimpleC.EE.QCP_demos_LLM
open SimpleC.EE.QCP_demos_LLM.kmp_rel_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance kmp_rel_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.main.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL patn0 : (List Int),
ALL text0 : (List Int),
ALL n : Int,
ALL m : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Signed I32)))
(fun ((patn, text) : Int × Int) =>
  (“ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))))
(fun ((patn, text) : Int × Int) (retval : Int) =>
  ((“ (retval = (-1)) ” &&
  “ ((@no_occurance Int) patn0 text0) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int)))))
  ||
  (“ (retval >= (0 : Int)) ” &&
  “ ((@first_occur Int) patn0 text0 retval) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))))) F)

noncomputable def FnPtrSpec.main.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "main" ) ) (Specs.main.default (programVariables := programVariables))

noncomputable def Specs.«match».low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL patn0 : (List Int),
ALL text0 : (List Int),
ALL vnext0 : (List Int),
ALL n : Int,
ALL m : Int,
ALL X : ((Option Int) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((patn, (text, vnext)) : Int × Int × Int) =>
  (“ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@match_loop Int) ((0 : Int)) (patn0) (text0) (vnext0)) X) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)))
(fun ((patn, (text, vnext)) : Int × Int × Int) (retval : Int) =>
  (EX ret : (Option Int),
  “ ((@MonadLib.safeExec Unit (Option Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (Option Int)) (ret)) X) ” &&
  “ (retval = (option_int_repr (ret))) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0))) F)

noncomputable def FnPtrSpec.«match».low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "match" ) ) (Specs.«match».low_level_spec (programVariables := programVariables))

noncomputable def Specs.«match».high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL patn0 : (List Int),
ALL text0 : (List Int),
ALL vnext0 : (List Int),
ALL n : Int,
ALL m : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((patn, (text, vnext)) : Int × Int × Int) =>
  (“ ((@is_prefix_func Int) vnext0 patn0) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ” &&
  “ (m < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)))
(fun ((patn, (text, vnext)) : Int × Int × Int) (retval : Int) =>
  ((“ (retval = (-1)) ” &&
  “ ((@no_occurance Int) patn0 text0) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0))
  ||
  (“ (retval >= (0 : Int)) ” &&
  “ ((@first_occur Int) patn0 text0 retval) ”
  &&  (charArray.full patn (n + 1) (patn0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full text (m + 1) (text0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext n vnext0)))) F)

noncomputable def FnPtrSpec.«match».high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "match" ) ) (Specs.«match».high_level_spec (programVariables := programVariables))

noncomputable def Specs.constr.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I32)))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL str : (List Int),
ALL n : Int,
ALL X : ((List Int) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I32))))
(fun (patn : Int) =>
  (“ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@constr_loop Int) ((0 : Int)) (str)) X) ” &&
  “ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))))
(fun (patn : Int) (retval : Int) =>
  (EX vnext : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (vnext)) X) ”
  &&  (intArray.full retval n vnext)
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int)))))) F)

noncomputable def FnPtrSpec.constr.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "constr" ) ) (Specs.constr.low_level_spec (programVariables := programVariables))

noncomputable def Specs.constr.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I32)))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL str : (List Int),
ALL n : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_pointer (CT_basic (CT_int Signed I32))))
(fun (patn : Int) =>
  (“ (n > (0 : Int)) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int))))))
(fun (patn : Int) (retval : Int) =>
  (EX vnext : (List Int),
  “ ((@is_prefix_func Int) vnext str) ”
  &&  (intArray.full retval n vnext)
  ** (charArray.full patn (n + 1) (str ++ ((0 : Int) :: (@List.nil Int)))))) F)

noncomputable def FnPtrSpec.constr.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "constr" ) ) (Specs.constr.high_level_spec (programVariables := programVariables))

noncomputable def Specs.inner.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I8)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL str0 : (List Int),
ALL vnext0 : (List Int),
ALL n : Int,
ALL m : Int,
ALL X : (Int -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I8)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((str, (vnext, (ch, j))) : Int × Int × Int × Int) =>
  (“ ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j)) X) ” &&
  “ (m <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)))
(fun ((str, (vnext, (ch, j))) : Int × Int × Int × Int) (retval : Int) =>
  (“ ((@MonadLib.safeExec Unit Int) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ Int) (retval)) X) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < (m + 1)) ”
  &&  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0))) F)

noncomputable def FnPtrSpec.inner.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "inner" ) ) (Specs.inner.low_level_spec (programVariables := programVariables))

noncomputable def Specs.inner.bind_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I8)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL B : Type,
ALL str0 : (List Int),
ALL vnext0 : (List Int),
ALL n : Int,
ALL m : Int,
ALL X : ((B) -> (Unit -> Prop)),
ALL f : (Int -> ( MonadLib.MonadErr.M  Unit (B))),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I8)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((str, (vnext, (ch, j))) : Int × Int × Int × Int) =>
  (“ ((@MonadLib.safeExec Unit (B)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ Int (B)) (((@inner_loop Int) ((0 : Int)) (str0) (vnext0) (ch) (j))) (f)) X) ” &&
  “ (m <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0)))
(fun ((str, (vnext, (ch, j))) : Int × Int × Int × Int) (retval : Int) =>
  (“ ((@MonadLib.safeExec Unit (B)) (@MonadLib.ATrue Unit) ((@applyf Int ( MonadLib.MonadErr.M  Unit (B))) (f) (retval)) X) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < (m + 1)) ”
  &&  (charArray.full str (n + 1) (str0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full vnext m vnext0))) F)

noncomputable def FnPtrSpec.inner.bind_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "inner" ) ) (Specs.inner.bind_spec (programVariables := programVariables))

noncomputable def Specs.strlen.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
ALL n : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I8)))], (CT_basic (CT_int Signed I32)))
(fun (s : Int) =>
  ((charArray.full s (n + 1) (l ++ ((0 : Int) :: (@List.nil Int))))))
(fun (s : Int) (retval : Int) =>
  (“ (retval = n) ”
  &&  (charArray.full s (n + 1) (l ++ ((0 : Int) :: (@List.nil Int)))))) F)

noncomputable def FnPtrSpec.strlen.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "strlen" ) ) (Specs.strlen.default (programVariables := programVariables))

noncomputable def Specs.free_int_array.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL n : Int,
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun (a : Int) =>
  ((intArray.full a n l)))
(fun (a : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free_int_array.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free_int_array" ) ) (Specs.free_int_array.default (programVariables := programVariables))

noncomputable def Specs.malloc_int_array.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I32)))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I32))))
(fun (n : Int) =>
  (“ (n > (0 : Int)) ”
  &&  emp))
(fun (n : Int) (retval : Int) =>
  (EX l : (List Int),
  (intArray.full retval n l))) F)

noncomputable def FnPtrSpec.malloc_int_array.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.kmp_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc_int_array" ) ) (Specs.malloc_int_array.default (programVariables := programVariables))

end SimpleC.EE.QCP_demos_human.kmp_rel_c_program_spec
