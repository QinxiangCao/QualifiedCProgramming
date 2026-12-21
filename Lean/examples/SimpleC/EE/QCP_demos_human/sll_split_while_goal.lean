import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.sll_split_while_c_program
import SimpleC.EE.QCP_demos_human.sll_split_while_c_program_spec
import SimpleC.EE.QCP_demos_human.sll_def_h_program
import SimpleC.EE.QCP_demos_LLM.sll_lib
import MonadLib.StateRelMonad.safeexec_lib
import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.sll_split_while_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.sll_split_while_c_program
open SimpleC.EE.QCP_demos_human.sll_def_h_program
open SimpleC.EE.QCP_demos_LLM
open MonadLib MonadLib.StateRelMonad
open SimpleC.EE.QCP_demos_LLM
open SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance sll_split_while_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def split_while_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (p_v_2 : Int) (q_v_2 : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH2 : (q_v = (0 : Int))) (PreH3 : (p_v = (0 : Int))) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (sll x l)
  ** ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 l1)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 l2)
  ** ((( &( "t" ) )) # Ptr |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def split_while_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (q_v_2 : Int) (l1_new : (List Int)) (x_data : Int) (x_next : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l1_new) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH2 : (l = (x_data :: l1_new))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (q_v = (0 : Int))) (PreH5 : (p_v = (0 : Int))) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((p) # Ptr |-> (x))
  ** (sll x (x_data :: l1))
  ** ((( &( "x" ) )) # Ptr |-> (x_next))
  ** (sll x_next l1_new)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 l2)
  ** ((( &( "t" ) )) # Ptr |-> (x_next))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def split_while_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (x : Int) (p : Int) (q : Int) (p_v : Int) (q_v : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) ((@List.nil Int)) ((@List.nil Int))) X)) ,
  (sll x l)
  ** ((p) # Ptr |-> (p_v))
  ** (sll p_v (@List.nil Int))
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v (@List.nil Int))
|--
  EX l_2 : (List Int), EX l1 : (List Int), EX l2 : (List Int), EX p_v_2 : Int, EX q_v_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l_2) (l1) (l2)) X) ” &&
  “ (q_v = (0 : Int)) ” &&
  “ (p_v = (0 : Int)) ”
  &&  (sll x l_2)
  ** ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 l1)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 l2)

noncomputable def split_while_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (l1_new : (List Int)) (x_data : Int) (x_next : Int) (l1_new_2 : (List Int)) (x_data_2 : Int) (x_next_2 : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l1_new_2) ((x_data :: l1)) ((x_data_2 :: l2))) X)) (PreH2 : (l1_new = (x_data_2 :: l1_new_2))) (PreH3 : (x_next ≠ (0 : Int))) (PreH4 : (l = (x_data :: l1_new))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : (q_v = (0 : Int))) (PreH7 : (p_v = (0 : Int))) ,
  ((p) # Ptr |-> (x))
  ** (sll x (x_data :: l1))
  ** ((q) # Ptr |-> (x_next))
  ** (sll x_next (x_data_2 :: l2))
  ** (sll x_next_2 l1_new_2)
  ** ((( &( "t" ) )) # Ptr |-> (x_next_2))
|--
  EX l_2 : (List Int), EX l1_2 : (List Int), EX l2_2 : (List Int), EX p_v_2 : Int, EX q_v_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l_2) (l1_2) (l2_2)) X) ” &&
  “ (q_v = (0 : Int)) ” &&
  “ (p_v = (0 : Int)) ”
  &&  (sll x_next_2 l_2)
  ** ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 l1_2)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 l2_2)
  ** ((( &( "t" ) )) # Ptr |->_)

noncomputable def split_while_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (q_v_2 : Int) (l1_new : (List Int)) (x_data : Int) (x_next : Int) ,
forall (PreH1 : (x_next = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l1_new) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH3 : (l = (x_data :: l1_new))) (PreH4 : (x ≠ (0 : Int))) (PreH5 : (q_v = (0 : Int))) (PreH6 : (p_v = (0 : Int))) ,
  ((p) # Ptr |-> (x))
  ** (sll x (x_data :: l1))
  ** (sll x_next l1_new)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 l2)
  ** ((( &( "t" ) )) # Ptr |-> (x_next))
|--
  EX l_2 : (List Int), EX l1_2 : (List Int), EX l2_2 : (List Int), EX p_v_2 : Int, EX q_v_3 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l_2) (l1_2) (l2_2)) X) ” &&
  “ (q_v = (0 : Int)) ” &&
  “ (p_v = (0 : Int)) ”
  &&  (sll x_next l_2)
  ** ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 l1_2)
  ** ((q) # Ptr |-> (q_v_3))
  ** (sll q_v_3 l2_2)
  ** ((( &( "t" ) )) # Ptr |->_)
) ∨
(
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (l1_new : (List Int)) (x_data : Int) (x_next : Int) ,
forall (PreH1 : (x_next = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l1_new) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH3 : (l = (x_data :: l1_new))) (PreH4 : (x ≠ (0 : Int))) (PreH5 : (q_v = (0 : Int))) (PreH6 : (p_v = (0 : Int))) ,
  (sll x_next l1_new)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel ((@List.nil Int)) ((x_data :: l1)) (l2)) X) ”
  &&  emp
)

noncomputable def split_while_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (l1_new : (List Int)) (x_data : Int) (x_next : Int) ,
forall (PreH1 : (x_next = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l1_new) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH3 : (l = (x_data :: l1_new))) (PreH4 : (x ≠ (0 : Int))) (PreH5 : (q_v = (0 : Int))) (PreH6 : (p_v = (0 : Int))) ,
  (sll x_next l1_new)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel ((@List.nil Int)) ((x_data :: l1)) (l2)) X) ”

noncomputable def split_while_entail_wit_2_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (l1_new : (List Int)) (x_data : Int) (x_next : Int) ,
forall (PreH1 : (x_next = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l1_new) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH3 : (l = (x_data :: l1_new))) (PreH4 : (x ≠ (0 : Int))) (PreH5 : (q_v = (0 : Int))) (PreH6 : (p_v = (0 : Int))) ,
  (sll x_next l1_new)
|--
  TT && emp 

noncomputable def split_while_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (p_v_2 : Int) (q_v_2 : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH3 : (q_v = (0 : Int))) (PreH4 : (p_v = (0 : Int))) ,
  (sll x l)
  ** ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 l1)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 l2)
|--
  EX s1 : (List Int), EX s2 : (List Int), EX p_v_3 : Int, EX q_v_3 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (s1) (s2)))) X) ”
  &&  ((p) # Ptr |-> (p_v_3))
  ** (sll p_v_3 s1)
  ** ((q) # Ptr |-> (q_v_3))
  ** (sll q_v_3 s2)
) ∨
(
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH3 : (q_v = (0 : Int))) (PreH4 : (p_v = (0 : Int))) ,
  (sll x l)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (l1) (l2)))) X) ”
  &&  emp
)

noncomputable def split_while_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH3 : (q_v = (0 : Int))) (PreH4 : (p_v = (0 : Int))) ,
  (sll x l)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (l1) (l2)))) X) ”

noncomputable def split_while_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH3 : (q_v = (0 : Int))) (PreH4 : (p_v = (0 : Int))) ,
  (sll x l)
|--
  TT && emp 

noncomputable def split_while_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (p_v_2 : Int) (q_v_2 : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH3 : (q_v = (0 : Int))) (PreH4 : (p_v = (0 : Int))) ,
  (sll x l)
  ** ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 l1)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 l2)
|--
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X) ” &&
  “ (q_v = (0 : Int)) ” &&
  “ (p_v = (0 : Int)) ”
  &&  (sll x l)
  ** ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 l1)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 l2)

noncomputable def split_while_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (p_v_2 : Int) (q_v_2 : Int) (l1_new : (List Int)) (x_data : Int) (x_next : Int) ,
forall (PreH1 : (l = (x_data :: l1_new))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH4 : (q_v = (0 : Int))) (PreH5 : (p_v = (0 : Int))) ,
  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (p_v_2))
  ** (sll x_next l1_new)
  ** ((p) # Ptr |-> (x))
  ** (sll p_v_2 l1)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 l2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel ((x_data :: l1_new)) (l1) (l2)) X) ” &&
  “ ((x_data :: l1_new) = (x_data :: l1_new)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (l = (x_data :: l1_new)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X) ” &&
  “ (q_v = (0 : Int)) ” &&
  “ (p_v = (0 : Int)) ”
  &&  ((p) # Ptr |-> (x))
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (p_v_2))
  ** (sll p_v_2 l1)
  ** (sll x_next l1_new)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 l2)

noncomputable def split_while_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (q_v_2 : Int) (l1_new : (List Int)) (x_data : Int) (x_next : Int) ,
forall (PreH1 : (x_next ≠ (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l1_new) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH3 : (l = (x_data :: l1_new))) (PreH4 : (x ≠ (0 : Int))) (PreH5 : (q_v = (0 : Int))) (PreH6 : (p_v = (0 : Int))) ,
  ((p) # Ptr |-> (x))
  ** (sll x (x_data :: l1))
  ** (sll x_next l1_new)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 l2)
|--
  EX y : Int,
  “ (x_next ≠ (0 : Int)) ” &&
  “ (x_next ≠ (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l1_new) (l2) ((x_data :: l1)))) (reversepair)) X) ” &&
  “ (l = (x_data :: l1_new)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (q_v = (0 : Int)) ” &&
  “ (p_v = (0 : Int)) ”
  &&  (sll x_next l1_new)
  ** (sll y l1)
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((p) # Ptr |-> (x))
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 l2)

noncomputable def split_while_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (p : Int) (q : Int) (p_v : Int) (q_v : Int) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (x : Int) (q_v_2 : Int) (l1_new : (List Int)) (x_data : Int) (x_next : Int) (y : Int) (l1_new_2 : (List Int)) (x_data_2 : Int) (x_next_2 : Int) ,
forall (PreH1 : (l1_new = (x_data_2 :: l1_new_2))) (PreH2 : (x_next ≠ (0 : Int))) (PreH3 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l1_new) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH4 : (l = (x_data :: l1_new))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : (q_v = (0 : Int))) (PreH7 : (p_v = (0 : Int))) ,
  ((&(((x_next) # struct "list") ->ₛ "data")) # Int |-> (x_data_2))
  ** ((&(((x_next) # struct "list") ->ₛ "next")) # Ptr |-> (q_v_2))
  ** (sll x_next_2 l1_new_2)
  ** (sll y l1)
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((p) # Ptr |-> (x))
  ** ((q) # Ptr |-> (x_next))
  ** (sll q_v_2 l2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel ((x_data_2 :: l1_new_2)) (l2) ((x_data :: l1)))) (reversepair)) X) ” &&
  “ ((x_data_2 :: l1_new_2) = (x_data_2 :: l1_new_2)) ” &&
  “ (x_next ≠ (0 : Int)) ” &&
  “ (l1_new = (x_data_2 :: l1_new_2)) ” &&
  “ (x_next ≠ (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l1_new) (l2) ((x_data :: l1)))) (reversepair)) X) ” &&
  “ (l = (x_data :: l1_new)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (q_v = (0 : Int)) ” &&
  “ (p_v = (0 : Int)) ”
  &&  ((q) # Ptr |-> (x_next))
  ** ((&(((x_next) # struct "list") ->ₛ "data")) # Int |-> (x_data_2))
  ** ((&(((x_next) # struct "list") ->ₛ "next")) # Ptr |-> (q_v_2))
  ** (sll q_v_2 l2)
  ** (sll x_next_2 l1_new_2)
  ** ((p) # Ptr |-> (x))
  ** (sll x (x_data :: l1))

noncomputable def split_while_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (sll x l1)
|--
  EX l1_new : (List Int), EX x_data : Int, EX x_next : Int,
  “ (l1 = (x_data :: l1_new)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (x_next))
  ** (sll x_next l1_new)

noncomputable def split_while_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l_new : (List Int)) (x_data : Int) (p : Int) (p_v : Int) (x : Int) (q : Int) (q_v : Int) (p_v_next : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH2 : (l = (x_data :: l_new))) (PreH3 : (p_v ≠ (0 : Int))) ,
  ((p) # Ptr |-> (p_v))
  ** ((&(((p_v) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((p_v) # struct "list") ->ₛ "next")) # Ptr |-> (p_v_next))
  ** (sll p_v_next l1)
  ** (sll x l_new)
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v l2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X) ”
  &&  ((p) # Ptr |-> (p_v))
  ** (sll p_v (x_data :: l1))
  ** (sll x l_new)
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v l2)
) ∨
(
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l_new : (List Int)) (x_data : Int) (p_v : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH2 : (l = (x_data :: l_new))) (PreH3 : (p_v ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X) ”
  &&  emp
)

noncomputable def split_while_which_implies_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l_new : (List Int)) (x_data : Int) (p_v : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH2 : (l = (x_data :: l_new))) (PreH3 : (p_v ≠ (0 : Int))) ,
  ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X)

noncomputable def split_while_which_implies_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (sll x l1)
|--
  EX l1_new : (List Int), EX x_data : Int, EX x_next : Int,
  “ (l1 = (x_data :: l1_new)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (x_next))
  ** (sll x_next l1_new)

noncomputable def split_while_which_implies_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l_new : (List Int)) (x_data : Int) (x_data2 : Int) (q : Int) (q_v : Int) (x : Int) (p : Int) (p_v : Int) (q_v_next : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH2 : (l = (x_data2 :: l_new))) (PreH3 : (q_v ≠ (0 : Int))) ,
  ((q) # Ptr |-> (q_v))
  ** ((&(((q_v) # struct "list") ->ₛ "data")) # Int |-> (x_data2))
  ** ((&(((q_v) # struct "list") ->ₛ "next")) # Ptr |-> (q_v_next))
  ** (sll q_v_next l2)
  ** (sll x l_new)
  ** ((p) # Ptr |-> (p_v))
  ** (sll p_v (x_data :: l1))
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l_new) ((x_data :: l1)) ((x_data2 :: l2))) X) ”
  &&  ((p) # Ptr |-> (p_v))
  ** (sll p_v (x_data :: l1))
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v (x_data2 :: l2))
  ** (sll x l_new)
) ∨
(
forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l_new : (List Int)) (x_data : Int) (x_data2 : Int) (q_v : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH2 : (l = (x_data2 :: l_new))) (PreH3 : (q_v ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l_new) ((x_data :: l1)) ((x_data2 :: l2))) X) ”
  &&  emp
)

noncomputable def split_while_which_implies_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_split_while_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (l_new : (List Int)) (x_data : Int) (x_data2 : Int) (q_v : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH2 : (l = (x_data2 :: l_new))) (PreH3 : (q_v ≠ (0 : Int))) ,
  ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l_new) ((x_data :: l1)) ((x_data2 :: l2))) X)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_split_while_safety_wit_1 : split_while_safety_wit_1 (programVariables := programVariables)
  proof_of_split_while_safety_wit_2 : split_while_safety_wit_2 (programVariables := programVariables)
  proof_of_split_while_entail_wit_1 : split_while_entail_wit_1 (programVariables := programVariables)
  proof_of_split_while_entail_wit_2_1 : split_while_entail_wit_2_1 (programVariables := programVariables)
  proof_of_split_while_partial_solve_wit_1 : split_while_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_split_while_partial_solve_wit_2 : split_while_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_split_while_partial_solve_wit_3 : split_while_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_split_while_partial_solve_wit_4 : split_while_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_split_while_which_implies_wit_1 : split_while_which_implies_wit_1 (programVariables := programVariables)
  proof_of_split_while_which_implies_wit_3 : split_while_which_implies_wit_3 (programVariables := programVariables)
  proof_of_split_while_entail_wit_2_2 : split_while_entail_wit_2_2 (programVariables := programVariables)
  proof_of_split_while_return_wit_1 : split_while_return_wit_1 (programVariables := programVariables)
  proof_of_split_while_which_implies_wit_2 : split_while_which_implies_wit_2 (programVariables := programVariables)
  proof_of_split_while_which_implies_wit_4 : split_while_which_implies_wit_4 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_human.sll_split_while_goal
