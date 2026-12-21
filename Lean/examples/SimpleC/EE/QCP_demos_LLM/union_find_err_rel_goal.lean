import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program
import SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program_spec
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.QCP_demos_LLM.union_find_err_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program
open MonadLib
open SimpleC.EE.QCP_demos_LLM.union_find_err_rel_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance union_find_err_rel_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def uf_find_c_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x < n)) (PreH5 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find (x)) X)) ,
  (intArray.full parent n ps)
  ** (intArray.full rank n rs)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((Znth x ps (0 : Int)) = ((@Znth Int) (x) (ps) ((0 : Int)))) ” &&
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) ((Znth x ps (0 : Int)))) X) ”
  &&  (intArray.full parent n ps)
  ** (intArray.full rank n rs)
) ∨
(
forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x < n)) (PreH5 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find (x)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) ((Znth x ps (0 : Int)))) X) ”
  &&  emp
)

noncomputable def uf_find_c_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x < n)) (PreH5 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find (x)) X)) ,
  ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) ((Znth x ps (0 : Int)))) X)

noncomputable def uf_find_c_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (p : Int) ,
forall (PreH1 : (p ≠ x)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) (PreH7 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X)) ,
  (intArray.full parent n ps)
  ** (intArray.full rank n rs)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ (p = ((@Znth Int) (x) (ps) ((0 : Int)))) ” &&
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Int) ((uf_find (p))) ((uf_find_after_rec (x)))) X) ”
  &&  (intArray.full parent n ps)
  ** (intArray.full rank n rs)
) ∨
(
forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (x : Int) (p : Int) ,
forall (PreH1 : (p ≠ x)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) (PreH7 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Int) ((uf_find (p))) ((uf_find_after_rec (x)))) X) ” &&
  “ (p < n) ” &&
  “ ((0 : Int) <= p) ”
  &&  emp
)

noncomputable def uf_find_c_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (x : Int) (p : Int) ,
forall (PreH1 : (p ≠ x)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) (PreH7 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X)) ,
  ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Int) ((uf_find (p))) ((uf_find_after_rec (x)))) X)

noncomputable def uf_find_c_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (x : Int) (p : Int) ,
forall (PreH1 : (p ≠ x)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) (PreH7 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X)) ,
  (p < n)

noncomputable def uf_find_c_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (x : Int) (p : Int) ,
forall (PreH1 : (p ≠ x)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) (PreH7 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X)) ,
  ((0 : Int) <= p)

noncomputable def uf_find_c_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (p : Int) (retval : Int) (ps1 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < n)) (PreH3 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Int)) ((uf_find_after_rec (x))) (retval)) X)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x < n)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p < n)) (PreH10 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) ,
  (intArray.full parent n ps1)
  ** (intArray.full rank n rs)
|--
  EX ps1_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < n) ” &&
  “ (p = ((@Znth Int) (x) (ps) ((0 : Int)))) ” &&
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps1_2) (rs)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Int)) ((uf_find_after_rec (x))) (retval)) X) ”
  &&  (intArray.full parent n ps1_2)
  ** (intArray.full rank n rs)

noncomputable def uf_find_c_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (ps1 : (List Int)) (r : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x < n)) (PreH5 : ((0 : Int) <= r)) (PreH6 : (r < n)) (PreH7 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) (PreH8 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Int)) ((uf_find_after_rec (x))) (r)) X)) ,
  (intArray.full parent n ((@replace_Znth Int) (x) (r) (ps1)))
  ** (intArray.full rank n rs)
|--
  EX ps1_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (p = ((@Znth Int) (x) (ps) ((0 : Int)))) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < n) ” &&
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (x) (r) (ps1_2))) (rs)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Int) (r)) X) ”
  &&  (intArray.full parent n ((@replace_Znth Int) (x) (r) (ps1_2)))
  ** (intArray.full rank n rs)
) ∨
(
forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (x : Int) (ps1 : (List Int)) (r : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x < n)) (PreH5 : ((0 : Int) <= r)) (PreH6 : (r < n)) (PreH7 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) (PreH8 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Int)) ((uf_find_after_rec (x))) (r)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (x) (r) (ps1))) (rs)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Int) (r)) X) ”
  &&  emp
)

noncomputable def uf_find_c_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (x : Int) (ps1 : (List Int)) (r : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x < n)) (PreH5 : ((0 : Int) <= r)) (PreH6 : (r < n)) (PreH7 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) (PreH8 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Int)) ((uf_find_after_rec (x))) (r)) X)) ,
  ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (x) (r) (ps1))) (rs)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Int) (r)) X)

noncomputable def uf_find_c_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (ps1 : (List Int)) (p : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) (PreH4 : ((0 : Int) <= r)) (PreH5 : (r < n)) (PreH6 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (x) (r) (ps1))) (rs)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Int) (r)) X)) ,
  (intArray.full parent n ((@replace_Znth Int) (x) (r) (ps1)))
  ** (intArray.full rank n rs)
|--
  EX ps1_2 : (List Int),
  “ ((0 : Int) <= r) ” &&
  “ (r < n) ” &&
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps1_2) (rs)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Int) (r)) X) ”
  &&  (intArray.full parent n ps1_2)
  ** (intArray.full rank n rs)

noncomputable def uf_find_c_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (p : Int) ,
forall (PreH1 : (p = x)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) (PreH7 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X)) ,
  (intArray.full parent n ps)
  ** (intArray.full rank n rs)
|--
  EX ps1 : (List Int),
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Int) (x)) X) ”
  &&  (intArray.full parent n ps1)
  ** (intArray.full rank n rs)
) ∨
(
forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (x : Int) (p : Int) ,
forall (PreH1 : (p = x)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) (PreH7 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Int) (x)) X) ”
  &&  emp
)

noncomputable def uf_find_c_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (x : Int) (p : Int) ,
forall (PreH1 : (p = x)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= x)) (PreH5 : (x < n)) (PreH6 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) (PreH7 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find_after_read (x) (p)) X)) ,
  ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Int) (x)) X)

noncomputable def uf_find_c_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x < n)) (PreH5 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find (x)) X)) ,
  (intArray.full parent n ps)
  ** (intArray.full rank n rs)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_find (x)) X) ”
  &&  (((parent + (x * sizeof(INT)))) # Int |-> ((Znth x ps (0 : Int))))
  ** (intArray.missing_i parent x (0 : Int) n ps)
  ** (intArray.full rank n rs)

noncomputable def uf_find_c_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x < n)) (PreH5 : ((0 : Int) <= p)) (PreH6 : (p < n)) (PreH7 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) (PreH8 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Int) ((uf_find (p))) ((uf_find_after_rec (x)))) X)) ,
  (intArray.full parent n ps)
  ** (intArray.full rank n rs)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Int) ((uf_find (p))) ((uf_find_after_rec (x)))) X) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < n) ” &&
  “ (p = ((@Znth Int) (x) (ps) ((0 : Int)))) ” &&
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Int) ((uf_find (p))) ((uf_find_after_rec (x)))) X) ”
  &&  (intArray.full parent n ps)
  ** (intArray.full rank n rs)

noncomputable def uf_find_c_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (X : (Int -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (ps1 : (List Int)) (r : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x < n)) (PreH5 : ((0 : Int) <= r)) (PreH6 : (r < n)) (PreH7 : (p = ((@Znth Int) (x) (ps) ((0 : Int))))) (PreH8 : ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Int)) ((uf_find_after_rec (x))) (r)) X)) ,
  (intArray.full parent n ps1)
  ** (intArray.full rank n rs)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < n) ” &&
  “ (p = ((@Znth Int) (x) (ps) ((0 : Int)))) ” &&
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Int)) ((uf_find_after_rec (x))) (r)) X) ”
  &&  (((parent + (x * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i parent x (0 : Int) n ps1)
  ** (intArray.full rank n rs)

noncomputable def uf_union_c_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (y : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : ((0 : Int) <= rx)) (PreH2 : (rx < n)) (PreH3 : ((0 : Int) <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx ≠ ry)) (PreH6 : (rx_rank = ry_rank)) (PreH7 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH8 : ((ry_rank + 1) <= INT_MAX)) (PreH9 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X)) ,
  ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "rank" ) )) # Ptr |-> (rank))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ry" ) )) # Int |-> (ry))
  ** ((( &( "rx_rank" ) )) # Int |-> (rx_rank))
  ** ((( &( "ry_rank" ) )) # Int |-> (ry_rank))
  ** (intArray.full parent n ((@replace_Znth Int) (rx) (ry) (ps2)))
  ** (intArray.full rank n rs2)
|--
  “ ((ry_rank + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ry_rank + 1)) ”

noncomputable def uf_union_c_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (y : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : ((0 : Int) <= rx)) (PreH2 : (rx < n)) (PreH3 : ((0 : Int) <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx ≠ ry)) (PreH6 : (rx_rank = ry_rank)) (PreH7 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH8 : ((ry_rank + 1) <= INT_MAX)) (PreH9 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X)) ,
  ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "rank" ) )) # Ptr |-> (rank))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** ((( &( "ry" ) )) # Int |-> (ry))
  ** ((( &( "rx_rank" ) )) # Int |-> (rx_rank))
  ** ((( &( "ry_rank" ) )) # Int |-> (ry_rank))
  ** (intArray.full parent n ((@replace_Znth Int) (rx) (ry) (ps2)))
  ** (intArray.full rank n rs2)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def uf_union_c_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ps : (List Int)) (rs : (List Int)) (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x < n)) (PreH5 : ((0 : Int) <= y)) (PreH6 : (y < n)) (PreH7 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_union (x) (y)) X)) ,
  (intArray.full parent n ps)
  ** (intArray.full rank n rs)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y < n) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Unit) ((uf_find (x))) ((uf_union_after_find_x (y)))) X) ”
  &&  (intArray.full parent n ps)
  ** (intArray.full rank n rs)
) ∨
(
forall (ps : (List Int)) (rs : (List Int)) (X : (Unit -> (uf_state -> Prop))) (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x < n)) (PreH5 : ((0 : Int) <= y)) (PreH6 : (y < n)) (PreH7 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_union (x) (y)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Unit) ((uf_find (x))) ((uf_union_after_find_x (y)))) X) ”
  &&  emp
)

noncomputable def uf_union_c_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (X : (Unit -> (uf_state -> Prop))) (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x < n)) (PreH5 : ((0 : Int) <= y)) (PreH6 : (y < n)) (PreH7 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) (uf_union (x) (y)) X)) ,
  ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Unit) ((uf_find (x))) ((uf_union_after_find_x (y)))) X)

noncomputable def uf_union_c_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rs : (List Int)) (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (y : Int) (retval : Int) (ps1 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < n)) (PreH3 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_x (y))) (retval)) X)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x < n)) (PreH8 : ((0 : Int) <= y)) (PreH9 : (y < n)) ,
  (intArray.full parent n ps1)
  ** (intArray.full rank n rs)
|--
  EX ps1_2 : (List Int), EX rs1 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < n) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y < n) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1_2) (rs1)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_x (y))) (retval)) X) ”
  &&  (intArray.full parent n ps1_2)
  ** (intArray.full rank n rs1)

noncomputable def uf_union_c_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (y : Int) (rs1 : (List Int)) (rx : Int) (retval : Int) (ps1 : (List Int)) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval < n)) (PreH3 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs1)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_y (rx))) (retval)) X)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((0 : Int) <= rx)) (PreH7 : (rx < n)) (PreH8 : ((0 : Int) <= y)) (PreH9 : (y < n)) ,
  (intArray.full parent n ps1)
  ** (intArray.full rank n rs1)
|--
  EX ps2 : (List Int), EX rs2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < n) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_y (rx))) (retval)) X) ”
  &&  (intArray.full parent n ps2)
  ** (intArray.full rank n rs2)

noncomputable def uf_union_c_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) ,
forall (PreH1 : (rx = ry)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= rx)) (PreH5 : (rx < n)) (PreH6 : ((0 : Int) <= ry)) (PreH7 : (ry < n)) (PreH8 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_y (rx))) (ry)) X)) ,
  (intArray.full parent n ps2)
  ** (intArray.full rank n rs2)
|--
  EX ps2_2 : (List Int), EX rs2_2 : (List Int),
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ (ry = rx) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2_2) (rs2_2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full parent n ps2_2)
  ** (intArray.full rank n rs2_2)
) ∨
(
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) ,
forall (PreH1 : (rx = ry)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= rx)) (PreH5 : (rx < n)) (PreH6 : ((0 : Int) <= ry)) (PreH7 : (ry < n)) (PreH8 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_y (rx))) (ry)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

noncomputable def uf_union_c_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) ,
forall (PreH1 : (rx = ry)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= rx)) (PreH5 : (rx < n)) (PreH6 : ((0 : Int) <= ry)) (PreH7 : (ry < n)) (PreH8 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_y (rx))) (ry)) X)) ,
  ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X)

noncomputable def uf_union_c_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) ,
forall (PreH1 : (rx ≠ ry)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= rx)) (PreH5 : (rx < n)) (PreH6 : ((0 : Int) <= ry)) (PreH7 : (ry < n)) (PreH8 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_y (rx))) (ry)) X)) ,
  (intArray.full rank n rs2)
  ** (intArray.full parent n ps2)
|--
  EX ps2_2 : (List Int), EX rs2_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ ((0 : Int) <= ry) ” &&
  “ (ry < n) ” &&
  “ (rx ≠ ry) ” &&
  “ ((Znth rx rs2 (0 : Int)) = ((@Znth Int) (rx) (rs2_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2_2) (rs2_2)))) (uf_union_after_rank_rx (rx) (ry) ((Znth rx rs2 (0 : Int)))) X) ”
  &&  (intArray.full parent n ps2_2)
  ** (intArray.full rank n rs2_2)
) ∨
(
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) ,
forall (PreH1 : (rx ≠ ry)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= rx)) (PreH5 : (rx < n)) (PreH6 : ((0 : Int) <= ry)) (PreH7 : (ry < n)) (PreH8 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_y (rx))) (ry)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_rx (rx) (ry) ((Znth rx rs2 (0 : Int)))) X) ”
  &&  emp
)

noncomputable def uf_union_c_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) ,
forall (PreH1 : (rx ≠ ry)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= rx)) (PreH5 : (rx < n)) (PreH6 : ((0 : Int) <= ry)) (PreH7 : (ry < n)) (PreH8 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_y (rx))) (ry)) X)) ,
  ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_rx (rx) (ry) ((Znth rx rs2 (0 : Int)))) X)

noncomputable def uf_union_c_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= rx)) (PreH4 : (rx < n)) (PreH5 : ((0 : Int) <= ry)) (PreH6 : (ry < n)) (PreH7 : (rx ≠ ry)) (PreH8 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH9 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_rx (rx) (ry) (rx_rank)) X)) ,
  (intArray.full rank n rs2)
  ** (intArray.full parent n ps2)
|--
  EX ps2_2 : (List Int), EX rs2_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ ((0 : Int) <= ry) ” &&
  “ (ry < n) ” &&
  “ (rx ≠ ry) ” &&
  “ (rx_rank = ((@Znth Int) (rx) (rs2_2) ((0 : Int)))) ” &&
  “ ((Znth ry rs2 (0 : Int)) = ((@Znth Int) (ry) (rs2_2) ((0 : Int)))) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2_2) (rs2_2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) ((Znth ry rs2 (0 : Int)))) X) ”
  &&  (intArray.full parent n ps2_2)
  ** (intArray.full rank n rs2_2)
) ∨
(
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= rx)) (PreH4 : (rx < n)) (PreH5 : ((0 : Int) <= ry)) (PreH6 : (ry < n)) (PreH7 : (rx ≠ ry)) (PreH8 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH9 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_rx (rx) (ry) (rx_rank)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) ((Znth ry rs2 (0 : Int)))) X) ”
  &&  emp
)

noncomputable def uf_union_c_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= rx)) (PreH4 : (rx < n)) (PreH5 : ((0 : Int) <= ry)) (PreH6 : (ry < n)) (PreH7 : (rx ≠ ry)) (PreH8 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH9 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_rx (rx) (ry) (rx_rank)) X)) ,
  ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) ((Znth ry rs2 (0 : Int)))) X)

noncomputable def uf_union_c_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : (ry_rank < rx_rank)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= rx)) (PreH5 : (rx < n)) (PreH6 : ((0 : Int) <= ry)) (PreH7 : (ry < n)) (PreH8 : (rx ≠ ry)) (PreH9 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH10 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH11 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X)) ,
  (intArray.full parent n ((@replace_Znth Int) (ry) (rx) (ps2)))
  ** (intArray.full rank n rs2)
|--
  EX ps2_2 : (List Int), EX rs2_2 : (List Int),
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ ((0 : Int) <= ry) ” &&
  “ (ry < n) ” &&
  “ (rx ≠ ry) ” &&
  “ (ry_rank < rx_rank) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (ry) (rx) (ps2_2))) (rs2_2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full parent n ((@replace_Znth Int) (ry) (rx) (ps2_2)))
  ** (intArray.full rank n rs2_2)
) ∨
(
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : (ry_rank < rx_rank)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= rx)) (PreH5 : (rx < n)) (PreH6 : ((0 : Int) <= ry)) (PreH7 : (ry < n)) (PreH8 : (rx ≠ ry)) (PreH9 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH10 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH11 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (ry) (rx) (ps2))) (rs2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

noncomputable def uf_union_c_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : (ry_rank < rx_rank)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= rx)) (PreH5 : (rx < n)) (PreH6 : ((0 : Int) <= ry)) (PreH7 : (ry < n)) (PreH8 : (rx ≠ ry)) (PreH9 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH10 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH11 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X)) ,
  ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (ry) (rx) (ps2))) (rs2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X)

noncomputable def uf_union_c_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : (rx_rank < ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= rx)) (PreH6 : (rx < n)) (PreH7 : ((0 : Int) <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx ≠ ry)) (PreH10 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH11 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH12 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X)) ,
  (intArray.full parent n ((@replace_Znth Int) (rx) (ry) (ps2)))
  ** (intArray.full rank n rs2)
|--
  EX ps2_2 : (List Int), EX rs2_2 : (List Int),
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ ((0 : Int) <= ry) ” &&
  “ (ry < n) ” &&
  “ (rx ≠ ry) ” &&
  “ (rx_rank < ry_rank) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2_2))) (rs2_2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full parent n ((@replace_Znth Int) (rx) (ry) (ps2_2)))
  ** (intArray.full rank n rs2_2)
) ∨
(
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : (rx_rank < ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= rx)) (PreH6 : (rx < n)) (PreH7 : ((0 : Int) <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx ≠ ry)) (PreH10 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH11 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH12 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (rs2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

noncomputable def uf_union_c_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : (rx_rank < ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= rx)) (PreH6 : (rx < n)) (PreH7 : ((0 : Int) <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx ≠ ry)) (PreH10 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH11 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH12 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X)) ,
  ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (rs2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X)

noncomputable def uf_union_c_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : (rx_rank >= ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= rx)) (PreH6 : (rx < n)) (PreH7 : ((0 : Int) <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx ≠ ry)) (PreH10 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH11 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH12 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X)) ,
  (intArray.full parent n ((@replace_Znth Int) (rx) (ry) (ps2)))
  ** (intArray.full rank n rs2)
|--
  EX ps2_2 : (List Int), EX rs2_2 : (List Int),
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ ((0 : Int) <= ry) ” &&
  “ (ry < n) ” &&
  “ (rx ≠ ry) ” &&
  “ (rx_rank = ry_rank) ” &&
  “ (ry_rank = ((@Znth Int) (ry) (rs2_2) ((0 : Int)))) ” &&
  “ ((ry_rank + 1) <= INT_MAX) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2_2))) (rs2_2)))) (bump_rank (ry)) X) ”
  &&  (intArray.full parent n ((@replace_Znth Int) (rx) (ry) (ps2_2)))
  ** (intArray.full rank n rs2_2)
) ∨
(
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : (rx_rank >= ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= rx)) (PreH6 : (rx < n)) (PreH7 : ((0 : Int) <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx ≠ ry)) (PreH10 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH11 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH12 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X) ” &&
  “ ((ry_rank + 1) <= INT_MAX) ”
  &&  emp
)

noncomputable def uf_union_c_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : (rx_rank >= ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= rx)) (PreH6 : (rx < n)) (PreH7 : ((0 : Int) <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx ≠ ry)) (PreH10 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH11 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH12 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X)) ,
  ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X)

noncomputable def uf_union_c_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : (rx_rank >= ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= rx)) (PreH6 : (rx < n)) (PreH7 : ((0 : Int) <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx ≠ ry)) (PreH10 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH11 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH12 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X)) ,
  ((ry_rank + 1) <= INT_MAX)

noncomputable def uf_union_c_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : ((0 : Int) <= rx)) (PreH2 : (rx < n)) (PreH3 : ((0 : Int) <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx ≠ ry)) (PreH6 : (rx_rank = ry_rank)) (PreH7 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH8 : ((ry_rank + 1) <= INT_MAX)) (PreH9 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X)) ,
  (intArray.full rank n ((@replace_Znth Int) (ry) ((ry_rank + 1)) (rs2)))
  ** (intArray.full parent n ((@replace_Znth Int) (rx) (ry) (ps2)))
|--
  EX ps2_2 : (List Int), EX rs2_2 : (List Int),
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ ((0 : Int) <= ry) ” &&
  “ (ry < n) ” &&
  “ (rx ≠ ry) ” &&
  “ (rx_rank = ry_rank) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2_2))) (((@replace_Znth Int) (ry) ((ry_rank + 1)) (rs2_2)))))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full parent n ((@replace_Znth Int) (rx) (ry) (ps2_2)))
  ** (intArray.full rank n ((@replace_Znth Int) (ry) ((ry_rank + 1)) (rs2_2)))
) ∨
(
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : ((0 : Int) <= rx)) (PreH2 : (rx < n)) (PreH3 : ((0 : Int) <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx ≠ ry)) (PreH6 : (rx_rank = ry_rank)) (PreH7 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH8 : ((ry_rank + 1) <= INT_MAX)) (PreH9 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (((@replace_Znth Int) (ry) ((ry_rank + 1)) (rs2)))))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

noncomputable def uf_union_c_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : ((0 : Int) <= rx)) (PreH2 : (rx < n)) (PreH3 : ((0 : Int) <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx ≠ ry)) (PreH6 : (rx_rank = ry_rank)) (PreH7 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH8 : ((ry_rank + 1) <= INT_MAX)) (PreH9 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X)) ,
  ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (((@replace_Znth Int) (ry) ((ry_rank + 1)) (rs2)))))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X)

noncomputable def uf_union_c_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) ,
forall (PreH1 : ((0 : Int) <= rx)) (PreH2 : (rx < n)) (PreH3 : (ry = rx)) (PreH4 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full parent n ps2)
  ** (intArray.full rank n rs2)
|--
  EX ps1 : (List Int), EX rs1 : (List Int),
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs1)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full parent n ps1)
  ** (intArray.full rank n rs1)

noncomputable def uf_union_c_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (ry_rank : Int) (rx_rank : Int) ,
forall (PreH1 : ((0 : Int) <= rx)) (PreH2 : (rx < n)) (PreH3 : ((0 : Int) <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx ≠ ry)) (PreH6 : (ry_rank < rx_rank)) (PreH7 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (ry) (rx) (ps2))) (rs2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full parent n ((@replace_Znth Int) (ry) (rx) (ps2)))
  ** (intArray.full rank n rs2)
|--
  EX ps1 : (List Int), EX rs1 : (List Int),
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs1)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full parent n ps1)
  ** (intArray.full rank n rs1)

noncomputable def uf_union_c_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : ((0 : Int) <= rx)) (PreH2 : (rx < n)) (PreH3 : ((0 : Int) <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx ≠ ry)) (PreH6 : (rx_rank < ry_rank)) (PreH7 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (rs2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full parent n ((@replace_Znth Int) (rx) (ry) (ps2)))
  ** (intArray.full rank n rs2)
|--
  EX ps1 : (List Int), EX rs1 : (List Int),
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs1)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full parent n ps1)
  ** (intArray.full rank n rs1)

noncomputable def uf_union_c_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : ((0 : Int) <= rx)) (PreH2 : (rx < n)) (PreH3 : ((0 : Int) <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx ≠ ry)) (PreH6 : (rx_rank = ry_rank)) (PreH7 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (((@replace_Znth Int) (ry) ((ry_rank + 1)) (rs2)))))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full parent n ((@replace_Znth Int) (rx) (ry) (ps2)))
  ** (intArray.full rank n ((@replace_Znth Int) (ry) ((ry_rank + 1)) (rs2)))
|--
  EX ps1 : (List Int), EX rs1 : (List Int),
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs1)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full parent n ps1)
  ** (intArray.full rank n rs1)

noncomputable def uf_union_c_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x < n)) (PreH5 : ((0 : Int) <= y)) (PreH6 : (y < n)) (PreH7 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Unit) ((uf_find (x))) ((uf_union_after_find_x (y)))) X)) ,
  (intArray.full parent n ps)
  ** (intArray.full rank n rs)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Unit) ((uf_find (x))) ((uf_union_after_find_x (y)))) X) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y < n) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Unit) ((uf_find (x))) ((uf_union_after_find_x (y)))) X) ”
  &&  (intArray.full parent n ps)
  ** (intArray.full rank n rs)

noncomputable def uf_union_c_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (y : Int) (ps1 : (List Int)) (rs1 : (List Int)) (rx : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= rx)) (PreH4 : (rx < n)) (PreH5 : ((0 : Int) <= y)) (PreH6 : (y < n)) (PreH7 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs1)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_x (y))) (rx)) X)) ,
  ((( &( "ry" ) )) # Int |->_)
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "rank" ) )) # Ptr |-> (rank))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** (intArray.full parent n ps1)
  ** (intArray.full rank n rs1)
|--
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs1)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Unit) ((uf_find (y))) ((uf_union_after_find_y (rx)))) X) ”
) ∨
(
forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (y : Int) (ps1 : (List Int)) (rs1 : (List Int)) (rx : Int) ,
forall (PreH1 : (rx <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x <= INT_MAX)) (PreH4 : (rx >= INT_MIN)) (PreH5 : (y >= INT_MIN)) (PreH6 : (x >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((0 : Int) <= rx)) (PreH11 : (rx < n)) (PreH12 : ((0 : Int) <= y)) (PreH13 : (y < n)) (PreH14 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs1)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_x (y))) (rx)) X)) ,
  ((( &( "ry" ) )) # Int |->_)
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "rank" ) )) # Ptr |-> (rank))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** (intArray.full parent n ps1)
  ** (intArray.full rank n rs1)
|--
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs1)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Unit) ((uf_find (y))) ((uf_union_after_find_y (rx)))) X) ”
)

noncomputable def uf_union_c_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) (y : Int) (ps1 : (List Int)) (rs1 : (List Int)) (rx : Int) ,
forall (PreH1 : (rx <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x <= INT_MAX)) (PreH4 : (rx >= INT_MIN)) (PreH5 : (y >= INT_MIN)) (PreH6 : (x >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((0 : Int) <= rx)) (PreH11 : (rx < n)) (PreH12 : ((0 : Int) <= y)) (PreH13 : (y < n)) (PreH14 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs1)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_x (y))) (rx)) X)) ,
  ((( &( "ry" ) )) # Int |->_)
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "rank" ) )) # Ptr |-> (rank))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "rx" ) )) # Int |-> (rx))
  ** (intArray.full parent n ps1)
  ** (intArray.full rank n rs1)
|--
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs1)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Unit) ((uf_find (y))) ((uf_union_after_find_y (rx)))) X) ”

noncomputable def uf_union_c_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (y : Int) (ps1 : (List Int)) (rs1 : (List Int)) (rx : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= rx)) (PreH4 : (rx < n)) (PreH5 : ((0 : Int) <= y)) (PreH6 : (y < n)) (PreH7 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs1)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_x (y))) (rx)) X)) ,
  (intArray.full parent n ps1)
  ** (intArray.full rank n rs1)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y < n) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs1)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int Unit) ((uf_find (y))) ((uf_union_after_find_y (rx)))) X) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y < n) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs1)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_x (y))) (rx)) X) ”
  &&  (intArray.full parent n ps1)
  ** (intArray.full rank n rs1)

noncomputable def uf_union_c_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  uf_union_c_partial_solve_wit_2_pure (programVariables := programVariables) -> uf_union_c_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def uf_union_c_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) ,
forall (PreH1 : (rx ≠ ry)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= rx)) (PreH5 : (rx < n)) (PreH6 : ((0 : Int) <= ry)) (PreH7 : (ry < n)) (PreH8 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_y (rx))) (ry)) X)) ,
  (intArray.full parent n ps2)
  ** (intArray.full rank n rs2)
|--
  “ (rx ≠ ry) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ ((0 : Int) <= ry) ” &&
  “ (ry < n) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state Unit)) ((uf_union_after_find_y (rx))) (ry)) X) ”
  &&  (((rank + (rx * sizeof(INT)))) # Int |-> ((Znth rx rs2 (0 : Int))))
  ** (intArray.missing_i rank rx (0 : Int) n rs2)
  ** (intArray.full parent n ps2)

noncomputable def uf_union_c_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((0 : Int) <= rx)) (PreH4 : (rx < n)) (PreH5 : ((0 : Int) <= ry)) (PreH6 : (ry < n)) (PreH7 : (rx ≠ ry)) (PreH8 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH9 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_rx (rx) (ry) (rx_rank)) X)) ,
  (intArray.full parent n ps2)
  ** (intArray.full rank n rs2)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ ((0 : Int) <= ry) ” &&
  “ (ry < n) ” &&
  “ (rx ≠ ry) ” &&
  “ (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int)))) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_rx (rx) (ry) (rx_rank)) X) ”
  &&  (((rank + (ry * sizeof(INT)))) # Int |-> ((Znth ry rs2 (0 : Int))))
  ** (intArray.missing_i rank ry (0 : Int) n rs2)
  ** (intArray.full parent n ps2)

noncomputable def uf_union_c_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : (ry_rank < rx_rank)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : ((0 : Int) <= rx)) (PreH5 : (rx < n)) (PreH6 : ((0 : Int) <= ry)) (PreH7 : (ry < n)) (PreH8 : (rx ≠ ry)) (PreH9 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH10 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH11 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X)) ,
  (intArray.full parent n ps2)
  ** (intArray.full rank n rs2)
|--
  “ (ry_rank < rx_rank) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ ((0 : Int) <= ry) ” &&
  “ (ry < n) ” &&
  “ (rx ≠ ry) ” &&
  “ (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int)))) ” &&
  “ (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int)))) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X) ”
  &&  (((parent + (ry * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i parent ry (0 : Int) n ps2)
  ** (intArray.full rank n rs2)

noncomputable def uf_union_c_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : (rx_rank < ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= rx)) (PreH6 : (rx < n)) (PreH7 : ((0 : Int) <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx ≠ ry)) (PreH10 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH11 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH12 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X)) ,
  (intArray.full parent n ps2)
  ** (intArray.full rank n rs2)
|--
  “ (rx_rank < ry_rank) ” &&
  “ (ry_rank >= rx_rank) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ ((0 : Int) <= ry) ” &&
  “ (ry < n) ” &&
  “ (rx ≠ ry) ” &&
  “ (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int)))) ” &&
  “ (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int)))) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X) ”
  &&  (((parent + (rx * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i parent rx (0 : Int) n ps2)
  ** (intArray.full rank n rs2)

noncomputable def uf_union_c_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : (rx_rank >= ry_rank)) (PreH2 : (ry_rank >= rx_rank)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((0 : Int) <= rx)) (PreH6 : (rx < n)) (PreH7 : ((0 : Int) <= ry)) (PreH8 : (ry < n)) (PreH9 : (rx ≠ ry)) (PreH10 : (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int))))) (PreH11 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH12 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X)) ,
  (intArray.full parent n ps2)
  ** (intArray.full rank n rs2)
|--
  “ (rx_rank >= ry_rank) ” &&
  “ (ry_rank >= rx_rank) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ ((0 : Int) <= ry) ” &&
  “ (ry < n) ” &&
  “ (rx ≠ ry) ” &&
  “ (rx_rank = ((@Znth Int) (rx) (rs2) ((0 : Int)))) ” &&
  “ (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int)))) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps2) (rs2)))) (uf_union_after_rank_ry (rx) (ry) (rx_rank) (ry_rank)) X) ”
  &&  (((parent + (rx * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i parent rx (0 : Int) n ps2)
  ** (intArray.full rank n rs2)

noncomputable def uf_union_c_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (Unit -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (ps2 : (List Int)) (rs2 : (List Int)) (rx : Int) (ry : Int) (rx_rank : Int) (ry_rank : Int) ,
forall (PreH1 : ((0 : Int) <= rx)) (PreH2 : (rx < n)) (PreH3 : ((0 : Int) <= ry)) (PreH4 : (ry < n)) (PreH5 : (rx ≠ ry)) (PreH6 : (rx_rank = ry_rank)) (PreH7 : (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int))))) (PreH8 : ((ry_rank + 1) <= INT_MAX)) (PreH9 : ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X)) ,
  (intArray.full parent n ((@replace_Znth Int) (rx) (ry) (ps2)))
  ** (intArray.full rank n rs2)
|--
  “ ((0 : Int) <= rx) ” &&
  “ (rx < n) ” &&
  “ ((0 : Int) <= ry) ” &&
  “ (ry < n) ” &&
  “ (rx ≠ ry) ” &&
  “ (rx_rank = ry_rank) ” &&
  “ (ry_rank = ((@Znth Int) (ry) (rs2) ((0 : Int)))) ” &&
  “ ((ry_rank + 1) <= INT_MAX) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (((@replace_Znth Int) (rx) (ry) (ps2))) (rs2)))) (bump_rank (ry)) X) ”
  &&  (((rank + (ry * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i rank ry (0 : Int) n rs2)
  ** (intArray.full parent n ((@replace_Znth Int) (rx) (ry) (ps2)))

noncomputable def uf_union_c_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (repr_of : (Int -> Int)) (n : Int) (parent : Int) (rank : Int) (x : Int) (y : Int) ,
  (“ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y < n) ” &&
  “ (uf_abstract (uf_state_of (n) (ps) (rs)) repr_of) ”
  &&  (intArray.full parent n ps)
  ** (intArray.full rank n rs))
|--
  EX ps_2 : (List Int),
  EX rs_2 : (List Int),
  EX X : (Unit -> (uf_state -> Prop)),
  (“ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y < n) ” &&
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps_2) (rs_2)))) (uf_union (x) (y)) X) ”
  &&  (intArray.full parent n ps_2)
  ** (intArray.full rank n rs_2))
  **
  (  (EX ps1_2 : (List Int), EX rs1_2 : (List Int),
  “ ((@MonadLib.safeExec uf_state Unit) ((@Eq uf_state) ((uf_state_of (n) (ps1_2) (rs1_2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full parent n ps1_2)
  ** (intArray.full rank n rs1_2))
  -*
  (EX ps1 : (List Int), EX rs1 : (List Int), EX repr_of1 : (Int -> Int),
  “ (uf_abstract (uf_state_of (n) (ps1) (rs1)) repr_of1) ” &&
  “ (merge (valid ((uf_state_of (n) (ps1) (rs1)))) repr_of x y repr_of1) ”
  &&  (intArray.full parent n ps1)
  ** (intArray.full rank n rs1)))

noncomputable def uf_find_c_low_level_spec_entail_low_level_spec_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (B : Type) (ps : (List Int)) (rs : (List Int)) (c : (Int -> ( MonadLib.MonadErr.M  uf_state (B)))) (X : ((B) -> (uf_state -> Prop))) (n : Int) (parent : Int) (rank : Int) (x : Int) ,
  (“ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((@MonadLib.safeExec uf_state (B)) ((@Eq uf_state) ((uf_state_of (n) (ps) (rs)))) ((@MonadLib.bind ( MonadLib.MonadErr.M  uf_state) _ Int (B)) ((uf_find (x))) (c)) X) ”
  &&  (intArray.full parent n ps)
  ** (intArray.full rank n rs))
|--
  EX ps_2 : (List Int),
  EX rs_2 : (List Int),
  EX X_2 : (Int -> (uf_state -> Prop)),
  (“ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps_2) (rs_2)))) (uf_find (x)) X_2) ”
  &&  (intArray.full parent n ps_2)
  ** (intArray.full rank n rs_2))
  **
  (ALL retval : Int,
  (EX ps1_2 : (List Int),
  “ ((0 : Int) <= retval) ” &&
  “ (retval < n) ” &&
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps1_2) (rs_2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Int) (retval)) X_2) ”
  &&  (intArray.full parent n ps1_2)
  ** (intArray.full rank n rs_2))
  -*
  (EX ps1 : (List Int),
  “ ((0 : Int) <= retval) ” &&
  “ (retval < n) ” &&
  “ ((@MonadLib.safeExec uf_state (B)) ((@Eq uf_state) ((uf_state_of (n) (ps1) (rs)))) ((@applyf Int ( MonadLib.MonadErr.M  uf_state (B))) (c) (retval)) X) ”
  &&  (intArray.full parent n ps1)
  ** (intArray.full rank n rs)))

noncomputable def uf_find_c_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.union_find_err_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (ps : (List Int)) (rs : (List Int)) (repr_of : (Int -> Int)) (n : Int) (parent : Int) (rank : Int) (x : Int) ,
  (“ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ (uf_abstract (uf_state_of (n) (ps) (rs)) repr_of) ”
  &&  (intArray.full parent n ps)
  ** (intArray.full rank n rs))
|--
  EX ps_2 : (List Int),
  EX rs_2 : (List Int),
  EX X : (Int -> (uf_state -> Prop)),
  (“ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < n) ” &&
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps_2) (rs_2)))) (uf_find (x)) X) ”
  &&  (intArray.full parent n ps_2)
  ** (intArray.full rank n rs_2))
  **
  (ALL retval : Int,
  (EX ps1_2 : (List Int),
  “ ((0 : Int) <= retval) ” &&
  “ (retval < n) ” &&
  “ ((@MonadLib.safeExec uf_state Int) ((@Eq uf_state) ((uf_state_of (n) (ps1_2) (rs_2)))) ((@MonadLib.ret ( MonadLib.MonadErr.M  uf_state) _ Int) (retval)) X) ”
  &&  (intArray.full parent n ps1_2)
  ** (intArray.full rank n rs_2))
  -*
  (EX ps1 : (List Int),
  “ (retval = (repr_of (x))) ” &&
  “ (uf_abstract (uf_state_of (n) (ps1) (rs)) repr_of) ”
  &&  (intArray.full parent n ps1)
  ** (intArray.full rank n rs)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_uf_find_c_entail_wit_3 : uf_find_c_entail_wit_3 (programVariables := programVariables)
  proof_of_uf_find_c_return_wit_1 : uf_find_c_return_wit_1 (programVariables := programVariables)
  proof_of_uf_find_c_partial_solve_wit_1 : uf_find_c_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_uf_find_c_partial_solve_wit_2 : uf_find_c_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_uf_find_c_partial_solve_wit_3 : uf_find_c_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_uf_union_c_safety_wit_1 : uf_union_c_safety_wit_1 (programVariables := programVariables)
  proof_of_uf_union_c_safety_wit_2 : uf_union_c_safety_wit_2 (programVariables := programVariables)
  proof_of_uf_union_c_entail_wit_2 : uf_union_c_entail_wit_2 (programVariables := programVariables)
  proof_of_uf_union_c_entail_wit_3 : uf_union_c_entail_wit_3 (programVariables := programVariables)
  proof_of_uf_union_c_return_wit_1 : uf_union_c_return_wit_1 (programVariables := programVariables)
  proof_of_uf_union_c_return_wit_2 : uf_union_c_return_wit_2 (programVariables := programVariables)
  proof_of_uf_union_c_return_wit_3 : uf_union_c_return_wit_3 (programVariables := programVariables)
  proof_of_uf_union_c_return_wit_4 : uf_union_c_return_wit_4 (programVariables := programVariables)
  proof_of_uf_union_c_partial_solve_wit_1 : uf_union_c_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_uf_union_c_partial_solve_wit_2 : uf_union_c_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_uf_union_c_partial_solve_wit_3 : uf_union_c_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_uf_union_c_partial_solve_wit_4 : uf_union_c_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_uf_union_c_partial_solve_wit_5 : uf_union_c_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_uf_union_c_partial_solve_wit_6 : uf_union_c_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_uf_union_c_partial_solve_wit_7 : uf_union_c_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_uf_union_c_partial_solve_wit_8 : uf_union_c_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_uf_find_c_entail_wit_1 : uf_find_c_entail_wit_1 (programVariables := programVariables)
  proof_of_uf_find_c_entail_wit_2 : uf_find_c_entail_wit_2 (programVariables := programVariables)
  proof_of_uf_find_c_entail_wit_4 : uf_find_c_entail_wit_4 (programVariables := programVariables)
  proof_of_uf_find_c_return_wit_2 : uf_find_c_return_wit_2 (programVariables := programVariables)
  proof_of_uf_union_c_entail_wit_1 : uf_union_c_entail_wit_1 (programVariables := programVariables)
  proof_of_uf_union_c_entail_wit_4 : uf_union_c_entail_wit_4 (programVariables := programVariables)
  proof_of_uf_union_c_entail_wit_5 : uf_union_c_entail_wit_5 (programVariables := programVariables)
  proof_of_uf_union_c_entail_wit_6 : uf_union_c_entail_wit_6 (programVariables := programVariables)
  proof_of_uf_union_c_entail_wit_7 : uf_union_c_entail_wit_7 (programVariables := programVariables)
  proof_of_uf_union_c_entail_wit_8 : uf_union_c_entail_wit_8 (programVariables := programVariables)
  proof_of_uf_union_c_entail_wit_9 : uf_union_c_entail_wit_9 (programVariables := programVariables)
  proof_of_uf_union_c_entail_wit_10 : uf_union_c_entail_wit_10 (programVariables := programVariables)
  proof_of_uf_union_c_partial_solve_wit_2_pure : uf_union_c_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_uf_union_c_low_level_spec_entail_high_level_spec : uf_union_c_low_level_spec_entail_high_level_spec (programVariables := programVariables)
  proof_of_uf_find_c_low_level_spec_entail_low_level_spec_aux : uf_find_c_low_level_spec_entail_low_level_spec_aux (programVariables := programVariables)
  proof_of_uf_find_c_low_level_spec_entail_high_level_spec : uf_find_c_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal
