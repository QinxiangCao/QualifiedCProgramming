import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program
import SimpleC.EE.QCP_demos_human.sll_def_h_program
import SimpleC.EE.QCP_demos_LLM.sll_lib
import MonadLib.StateRelMonad.safeexec_lib
import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program
open SimpleC.EE.QCP_demos_human.sll_def_h_program
open SimpleC.EE.QCP_demos_LLM
open MonadLib MonadLib.StateRelMonad
open SimpleC.EE.QCP_demos_LLM
open SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance sll_merge_rel_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.merge_sort3.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
ALL X : ((List Int) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun (x : Int) =>
  (“ (((@Zlength Int) (l)) <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X) ”
  &&  (sll x l)))
(fun (x : Int) (retval : Int) =>
  (EX l0 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0)) X) ”
  &&  (sll retval l0))) F)

noncomputable def FnPtrSpec.merge_sort3.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "merge_sort3" ) ) (Specs.merge_sort3.low_level_spec (programVariables := programVariables))

noncomputable def Specs.merge_sort3.low_level_spec_aux [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL B : Type,
ALL l : (List Int),
ALL c : ((List Int) -> ( MonadLib.StateRelMonad.M  Unit (B))),
ALL X : ((B) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun (x : Int) =>
  (“ (((@Zlength Int) (l)) <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (B)) ((gmergesortrec (l))) (c)) X) ”
  &&  (sll x l)))
(fun (x : Int) (retval : Int) =>
  (EX l0 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (B))) (c) (l0)) X) ”
  &&  (sll retval l0))) F)

noncomputable def FnPtrSpec.merge_sort3.low_level_spec_aux [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "merge_sort3" ) ) (Specs.merge_sort3.low_level_spec_aux (programVariables := programVariables))

noncomputable def Specs.merge_sort3.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun (x : Int) =>
  (“ (((@Zlength Int) (l)) <= INT_MAX) ”
  &&  (sll x l)))
(fun (x : Int) (retval : Int) =>
  (EX l0 : (List Int),
  “ (Permutation l l0) ” &&
  “ (incr l0) ”
  &&  (sll retval l0))) F)

noncomputable def FnPtrSpec.merge_sort3.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "merge_sort3" ) ) (Specs.merge_sort3.high_level_spec (programVariables := programVariables))

noncomputable def Specs.merge_sort2.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
ALL X : ((List Int) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun (x : Int) =>
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X) ”
  &&  (sll x l)))
(fun (x : Int) (retval : Int) =>
  (EX l0 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0)) X) ”
  &&  (sll retval l0))) F)

noncomputable def FnPtrSpec.merge_sort2.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "merge_sort2" ) ) (Specs.merge_sort2.low_level_spec (programVariables := programVariables))

noncomputable def Specs.merge_sort2.low_level_spec_aux [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL B : Type,
ALL l : (List Int),
ALL c : ((List Int) -> ( MonadLib.StateRelMonad.M  Unit (B))),
ALL X : ((B) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun (x : Int) =>
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (B)) ((gmergesortrec (l))) (c)) X) ”
  &&  (sll x l)))
(fun (x : Int) (retval : Int) =>
  (EX l0 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (B))) (c) (l0)) X) ”
  &&  (sll retval l0))) F)

noncomputable def FnPtrSpec.merge_sort2.low_level_spec_aux [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "merge_sort2" ) ) (Specs.merge_sort2.low_level_spec_aux (programVariables := programVariables))

noncomputable def Specs.merge_sort2.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun (x : Int) =>
  ((sll x l)))
(fun (x : Int) (retval : Int) =>
  (EX l0 : (List Int),
  “ (Permutation l l0) ” &&
  “ (incr l0) ”
  &&  (sll retval l0))) F)

noncomputable def FnPtrSpec.merge_sort2.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "merge_sort2" ) ) (Specs.merge_sort2.high_level_spec (programVariables := programVariables))

noncomputable def Specs.length.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_basic (CT_int Signed I32)))
(fun (x : Int) =>
  (“ (((@Zlength Int) (l)) <= INT_MAX) ”
  &&  (sll x l)))
(fun (x : Int) (retval : Int) =>
  (“ (retval = ((@Zlength Int) (l))) ”
  &&  (sll x l))) F)

noncomputable def FnPtrSpec.length.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "length" ) ) (Specs.length.default (programVariables := programVariables))

noncomputable def Specs.insertion_sort.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun (x : Int) =>
  ((sll x l)))
(fun (x : Int) (retval : Int) =>
  (EX l0 : (List Int),
  “ (Permutation l l0) ” &&
  “ (incr l0) ”
  &&  (sll retval l0))) F)

noncomputable def FnPtrSpec.insertion_sort.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "insertion_sort" ) ) (Specs.insertion_sort.default (programVariables := programVariables))

noncomputable def Specs.merge_sort.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
ALL X : ((List Int) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun (x : Int) =>
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (mergesortrec (l)) X) ”
  &&  (sll x l)))
(fun (x : Int) (retval : Int) =>
  (EX l0 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0)) X) ”
  &&  (sll retval l0))) F)

noncomputable def FnPtrSpec.merge_sort.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "merge_sort" ) ) (Specs.merge_sort.low_level_spec (programVariables := programVariables))

noncomputable def Specs.merge_sort.low_level_spec_aux [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL B : Type,
ALL l : (List Int),
ALL c : ((List Int) -> ( MonadLib.StateRelMonad.M  Unit (B))),
ALL X : ((B) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun (x : Int) =>
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (B)) ((mergesortrec (l))) (c)) X) ”
  &&  (sll x l)))
(fun (x : Int) (retval : Int) =>
  (EX l0 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (B))) (c) (l0)) X) ”
  &&  (sll retval l0))) F)

noncomputable def FnPtrSpec.merge_sort.low_level_spec_aux [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "merge_sort" ) ) (Specs.merge_sort.low_level_spec_aux (programVariables := programVariables))

noncomputable def Specs.merge_sort.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun (x : Int) =>
  ((sll x l)))
(fun (x : Int) (retval : Int) =>
  (EX l0 : (List Int),
  “ (Permutation l l0) ” &&
  “ (incr l0) ”
  &&  (sll retval l0))) F)

noncomputable def FnPtrSpec.merge_sort.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "merge_sort" ) ) (Specs.merge_sort.high_level_spec (programVariables := programVariables))

noncomputable def Specs.split_rec.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0))), (CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
ALL l1 : (List Int),
ALL l2 : (List Int),
ALL X : (((List Int) × (List Int)) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0))), (CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0)))], (CT_basic CT_void))
(fun ((x, (p, q)) : Int × Int × Int) =>
  (EX p_v : Int, EX q_v : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X) ”
  &&  (sll x l)
  ** ((p) # Ptr |-> (p_v))
  ** (sll p_v l1)
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v l2)))
(fun ((x, (p, q)) : Int × Int × Int) (_ : Unit) =>
  (EX s1 : (List Int), EX s2 : (List Int), EX p_v_2 : Int, EX q_v_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (s1) (s2)))) X) ”
  &&  ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 s1)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 s2))) F)

noncomputable def FnPtrSpec.split_rec.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "split_rec" ) ) (Specs.split_rec.low_level_spec (programVariables := programVariables))

noncomputable def Specs.split_rec.low_level_spec_aux [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0))), (CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL B : Type,
ALL l : (List Int),
ALL l1 : (List Int),
ALL l2 : (List Int),
ALL c : (((List Int) × (List Int)) -> ( MonadLib.StateRelMonad.M  Unit (B))),
ALL X : ((B) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0))), (CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0)))], (CT_basic CT_void))
(fun ((x, (p, q)) : Int × Int × Int) =>
  (EX p_v : Int, EX q_v : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (B)) ((split_rec_rel (l) (l1) (l2))) (c)) X) ”
  &&  (sll x l)
  ** ((p) # Ptr |-> (p_v))
  ** (sll p_v l1)
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v l2)))
(fun ((x, (p, q)) : Int × Int × Int) (_ : Unit) =>
  (EX s1 : (List Int), EX s2 : (List Int), EX p_v_2 : Int, EX q_v_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit (B))) (c) ((maketuple (s1) (s2)))) X) ”
  &&  ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 s1)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 s2))) F)

noncomputable def FnPtrSpec.split_rec.low_level_spec_aux [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "split_rec" ) ) (Specs.split_rec.low_level_spec_aux (programVariables := programVariables))

noncomputable def Specs.split_rec.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0))), (CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
ALL X : (((List Int) × (List Int)) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0))), (CT_pointer (CT_pointer (CT_struct (CTN_named "list") 0)))], (CT_basic CT_void))
(fun ((x, (p, q)) : Int × Int × Int) =>
  (EX p_v : Int, EX q_v : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rel (l)) X) ”
  &&  (sll x l)
  ** ((p) # Ptr |-> (p_v))
  ** (sll p_v (@List.nil Int))
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v (@List.nil Int))))
(fun ((x, (p, q)) : Int × Int × Int) (_ : Unit) =>
  (EX s1 : (List Int), EX s2 : (List Int), EX p_v_2 : Int, EX q_v_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (s1) (s2)))) X) ”
  &&  ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 s1)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 s2))) F)

noncomputable def FnPtrSpec.split_rec.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "split_rec" ) ) (Specs.split_rec.high_level_spec (programVariables := programVariables))

noncomputable def Specs.merge.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0))) :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL s1 : (List Int),
ALL s2 : (List Int),
ALL X : ((List Int) -> (Unit -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "list") 0)), (CT_pointer (CT_struct (CTN_named "list") 0))], (CT_pointer (CT_struct (CTN_named "list") 0)))
(fun ((x, y) : Int × Int) =>
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (s1) (s2)) X) ”
  &&  (sll x s1)
  ** (sll y s2)))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (EX s3 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s3)) X) ”
  &&  (sll retval s3))) F)

noncomputable def FnPtrSpec.merge.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "merge" ) ) (Specs.merge.default (programVariables := programVariables))

end SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program_spec
