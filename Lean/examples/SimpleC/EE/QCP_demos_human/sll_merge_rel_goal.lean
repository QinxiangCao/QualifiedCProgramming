import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program
import SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program_spec
import SimpleC.EE.QCP_demos_human.sll_def_h_program
import SimpleC.EE.QCP_demos_LLM.sll_lib
import MonadLib.StateRelMonad.safeexec_lib
import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.sll_merge_rel_goal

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

local instance sll_merge_rel_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def merge_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (t : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** (sll x l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (sll y l2)
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((t) # Ptr |->_)
  ** (sllbseg ( &( "ret" ) ) t l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def merge_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (t : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** (sll x l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (sll y l2)
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((t) # Ptr |->_)
  ** (sllbseg ( &( "ret" ) ) t l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def merge_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (t : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** (sll x l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (sll y l2)
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((t) # Ptr |->_)
  ** (sllbseg ( &( "ret" ) ) t l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def merge_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (s1 : (List Int)) (s2 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) (y : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (s1) (s2)) X)) ,
  ((( &( "ret" ) )) # Ptr |->_)
  ** (sll x s1)
  ** (sll y s2)
|--
  EX l1 : (List Int), EX l2 : (List Int), EX l3 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X) ”
  &&  (sll x l1)
  ** (sll y l2)
  ** ((( &( "ret" ) )) # Ptr |->_)
  ** (sllbseg ( &( "ret" ) ) ( &( "ret" ) ) l3)
) ∨
(
forall (s1 : (List Int)) (s2 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (s1) (s2)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (s1) (s2) ((@List.nil Int))) X) ”
  &&  emp
)

noncomputable def merge_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (s1 : (List Int)) (s2 : (List Int)) (X : ((List Int) -> (Unit -> Prop))) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (s1) (s2)) X)) ,
  ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (s1) (s2) ((@List.nil Int))) X)

noncomputable def merge_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (t : Int) (l1_new : (List Int)) (x_data : Int) (x_next : Int) (l2_new : (List Int)) (y_data : Int) (y_next : Int) ,
forall (PreH1 : (x_data < y_data)) (PreH2 : (l2 = (y_data :: l2_new))) (PreH3 : (l1 = (x_data :: l1_new))) (PreH4 : (y ≠ (0 : Int))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (y_data))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_next))
  ** (sll y_next l2_new)
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (x_next))
  ** (sll x_next l1_new)
  ** ((t) # Ptr |-> (x))
  ** (sllbseg ( &( "ret" ) ) t l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X) ”
  &&  (sll x_next l1_2)
  ** (sll y l2_2)
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |->_)
  ** (sllbseg ( &( "ret" ) ) &(((x) # struct "list") ->ₛ "next") l3_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (t : Int) (l1_new : (List Int)) (x_data : Int) (l2_new : (List Int)) (y_data : Int) ,
forall (PreH1 : (x_data <= INT_MAX)) (PreH2 : (x_data >= INT_MIN)) (PreH3 : (x_data < y_data)) (PreH4 : (l2 = (y_data :: l2_new))) (PreH5 : (l1 = (x_data :: l1_new))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((t) # Ptr |-> (x))
  ** (sllbseg ( &( "ret" ) ) t l3)
|--
  EX l3_2 : (List Int),
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1_new) ((y_data :: l2_new)) (l3_2)) X) ”
  &&  (sllbseg ( &( "ret" ) ) &(((x) # struct "list") ->ₛ "next") l3_2)
)

noncomputable def merge_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (t : Int) (l1_new : (List Int)) (x_data : Int) (x_next : Int) (l2_new : (List Int)) (y_data : Int) (y_next : Int) ,
forall (PreH1 : (x_data >= y_data)) (PreH2 : (l2 = (y_data :: l2_new))) (PreH3 : (l1 = (x_data :: l1_new))) (PreH4 : (y ≠ (0 : Int))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (y_data))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_next))
  ** (sll y_next l2_new)
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (x_next))
  ** (sll x_next l1_new)
  ** ((t) # Ptr |-> (y))
  ** (sllbseg ( &( "ret" ) ) t l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1_2) (l2_2) (l3_2)) X) ”
  &&  (sll x l1_2)
  ** (sll y_next l2_2)
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |->_)
  ** (sllbseg ( &( "ret" ) ) &(((y) # struct "list") ->ₛ "next") l3_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (t : Int) (l1_new : (List Int)) (x_data : Int) (l2_new : (List Int)) (y_data : Int) ,
forall (PreH1 : (y_data <= INT_MAX)) (PreH2 : (y_data >= INT_MIN)) (PreH3 : (x_data >= y_data)) (PreH4 : (l2 = (y_data :: l2_new))) (PreH5 : (l1 = (x_data :: l1_new))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (y_data))
  ** ((t) # Ptr |-> (y))
  ** (sllbseg ( &( "ret" ) ) t l3)
|--
  EX l3_2 : (List Int),
  “ (x ≠ (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel ((x_data :: l1_new)) (l2_new) (l3_2)) X) ”
  &&  (sllbseg ( &( "ret" ) ) &(((y) # struct "list") ->ₛ "next") l3_2)
)

noncomputable def merge_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (ret : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  (sllseg ret y l3)
  ** (sll x l1)
  ** (sll y l2)
|--
  EX s3 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s3)) X) ”
  &&  (sll ret s3)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (ret : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  (sllseg ret y l3)
  ** (sll x l1)
  ** (sll y l2)
|--
  EX s3 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s3)) X) ”
  &&  (sll ret s3)
)

noncomputable def merge_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (ret : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  (sllseg ret x l3)
  ** (sll x l1)
  ** (sll y l2)
|--
  EX s3 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s3)) X) ”
  &&  (sll ret s3)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (ret : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  (sllseg ret x l3)
  ** (sll x l1)
  ** (sll y l2)
|--
  EX s3 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s3)) X) ”
  &&  (sll ret s3)
)

noncomputable def merge_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (t : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  (sll x l1)
  ** (sll y l2)
  ** ((t) # Ptr |->_)
  ** (sllbseg ( &( "ret" ) ) t l3)
|--
  “ (x ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X) ”
  &&  (sll x l1)
  ** (sll y l2)
  ** ((t) # Ptr |->_)
  ** (sllbseg ( &( "ret" ) ) t l3)

noncomputable def merge_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (t : Int) (l1_new : (List Int)) (x_data : Int) (x_next : Int) ,
forall (PreH1 : (l1 = (x_data :: l1_new))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (x_next))
  ** (sll x_next l1_new)
  ** (sll y l2)
  ** ((t) # Ptr |->_)
  ** (sllbseg ( &( "ret" ) ) t l3)
|--
  “ (y ≠ (0 : Int)) ” &&
  “ (l1 = (x_data :: l1_new)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X) ”
  &&  (sll y l2)
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (x_next))
  ** (sll x_next l1_new)
  ** ((t) # Ptr |->_)
  ** (sllbseg ( &( "ret" ) ) t l3)

noncomputable def merge_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (t : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  (sll x l1)
  ** (sll y l2)
  ** ((t) # Ptr |-> (x))
  ** (sllbseg ( &( "ret" ) ) t l3)
|--
  “ (y = (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X) ”
  &&  ((t) # Ptr |-> (x))
  ** (sllbseg ( &( "ret" ) ) t l3)
  ** (sll x l1)
  ** (sll y l2)

noncomputable def merge_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (t : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X)) ,
  (sll x l1)
  ** (sll y l2)
  ** ((t) # Ptr |-> (y))
  ** (sllbseg ( &( "ret" ) ) t l3)
|--
  “ (x = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_from_mid_rel (l1) (l2) (l3)) X) ”
  &&  ((t) # Ptr |-> (y))
  ** (sllbseg ( &( "ret" ) ) t l3)
  ** (sll x l1)
  ** (sll y l2)

noncomputable def merge_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (sll x l1)
|--
  EX l1_new : (List Int), EX x_data : Int, EX x_next : Int,
  “ (l1 = (x_data :: l1_new)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (x_next))
  ** (sll x_next l1_new)

noncomputable def merge_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l2 : (List Int)) (y : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) ,
  (sll y l2)
|--
  EX l2_new : (List Int), EX y_data : Int, EX y_next : Int,
  “ (l2 = (y_data :: l2_new)) ”
  &&  ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (y_data))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_next))
  ** (sll y_next l2_new)

noncomputable def merge_which_implies_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l3 : (List Int)) (u : Int) (t : Int) ,
  ((t) # Ptr |-> (u))
  ** (sllbseg ( &( "ret" ) ) t l3)
|--
  EX ret : Int,
  ((( &( "ret" ) )) # Ptr |-> (ret))
  ** (sllseg ret u l3)
) ∨
(
forall (l3 : (List Int)) (u : Int) (t : Int) ,
  ((t) # Ptr |-> (u))
  ** (sllbseg ( &( "ret" ) ) t l3)
|--
  EX ret : Int,
  ((( &( "ret" ) )) # Ptr |-> (ret))
  ** (sllseg ret u l3)
)

noncomputable def split_rec_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (x : Int) (p : Int) (q : Int) (p_v : Int) (q_v : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (sll x l)
  ** ((p) # Ptr |-> (p_v))
  ** (sll p_v l1)
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v l2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def split_rec_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (x : Int) (p : Int) (q : Int) (p_v : Int) (q_v : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) ,
  (sll x l)
  ** ((p) # Ptr |-> (p_v))
  ** (sll p_v l1)
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v l2)
|--
  EX s1 : (List Int), EX s2 : (List Int), EX p_v_2 : Int, EX q_v_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (s1) (s2)))) X) ”
  &&  ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 s1)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 s2)
) ∨
(
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) ,
  (sll x l)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (l1) (l2)))) X) ”
  &&  emp
)

noncomputable def split_rec_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) ,
  (sll x l)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (l1) (l2)))) X) ”

noncomputable def split_rec_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (x : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) ,
  (sll x l)
|--
  TT && emp 

noncomputable def split_rec_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (x : Int) (p : Int) (q : Int) (l_new : (List Int)) (x_data : Int) (s1 : (List Int)) (s2 : (List Int)) (p_v : Int) (q_v : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit ((List Int) × (List Int)))) (reversepair) ((maketuple (s1) (s2)))) X)) (PreH2 : (l = (x_data :: l_new))) (PreH3 : (x ≠ (0 : Int))) ,
  ((q) # Ptr |-> (p_v))
  ** (sll p_v s1)
  ** ((p) # Ptr |-> (q_v))
  ** (sll q_v s2)
|--
  EX s1_2 : (List Int), EX s2_2 : (List Int), EX p_v_2 : Int, EX q_v_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (s1_2) (s2_2)))) X) ”
  &&  ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 s1_2)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 s2_2)
) ∨
(
forall (l : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (x : Int) (l_new : (List Int)) (x_data : Int) (s1 : (List Int)) (s2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit ((List Int) × (List Int)))) (reversepair) ((maketuple (s1) (s2)))) X)) (PreH2 : (l = (x_data :: l_new))) (PreH3 : (x ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (s2) (s1)))) X) ”
  &&  emp
)

noncomputable def split_rec_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (x : Int) (l_new : (List Int)) (x_data : Int) (s1 : (List Int)) (s2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit ((List Int) × (List Int)))) (reversepair) ((maketuple (s1) (s2)))) X)) (PreH2 : (l = (x_data :: l_new))) (PreH3 : (x ≠ (0 : Int))) ,
  ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (s2) (s1)))) X)

noncomputable def split_rec_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (x : Int) (p : Int) (q : Int) (p_v : Int) (q_v : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) ,
  (sll x l)
  ** ((p) # Ptr |-> (p_v))
  ** (sll p_v l1)
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v l2)
|--
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X) ”
  &&  (sll x l)
  ** ((p) # Ptr |-> (p_v))
  ** (sll p_v l1)
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v l2)

noncomputable def split_rec_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (x : Int) (p : Int) (q : Int) (p_v : Int) (q_v : Int) (l_new : (List Int)) (x_data : Int) (x_next : Int) ,
forall (PreH1 : (l = (x_data :: l_new))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) ,
  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (p_v))
  ** (sll x_next l_new)
  ** ((p) # Ptr |-> (x))
  ** (sll p_v l1)
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v l2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X) ” &&
  “ (l = (x_data :: l_new)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (l = (x_data :: l_new)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X) ”
  &&  ((p) # Ptr |-> (x))
  ** ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (p_v))
  ** (sll p_v l1)
  ** (sll x_next l_new)
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v l2)

noncomputable def split_rec_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (x : Int) (p : Int) (q : Int) (q_v : Int) (l_new : (List Int)) (x_data : Int) (x_next : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X)) (PreH2 : (l = (x_data :: l_new))) (PreH3 : (x ≠ (0 : Int))) ,
  ((p) # Ptr |-> (x))
  ** (sll x (x_data :: l1))
  ** (sll x_next l_new)
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v l2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X) ” &&
  “ (l = (x_data :: l_new)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  (sll x_next l_new)
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v l2)
  ** ((p) # Ptr |-> (x))
  ** (sll x (x_data :: l1))

noncomputable def split_rec_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) ,
  (sll x l)
|--
  EX l_new : (List Int), EX x_data : Int, EX x_next : Int,
  “ (l = (x_data :: l_new)) ”
  &&  ((&(((x) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((x) # struct "list") ->ₛ "next")) # Ptr |-> (x_next))
  ** (sll x_next l_new)

noncomputable def split_rec_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l_new : (List Int)) (x_data : Int) (p : Int) (p_v : Int) (t : Int) (p_v_next : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH2 : (l = (x_data :: l_new))) (PreH3 : (p_v ≠ (0 : Int))) ,
  ((p) # Ptr |-> (p_v))
  ** ((&(((p_v) # struct "list") ->ₛ "data")) # Int |-> (x_data))
  ** ((&(((p_v) # struct "list") ->ₛ "next")) # Ptr |-> (p_v_next))
  ** (sll p_v_next l1)
  ** (sll t l_new)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X) ”
  &&  ((p) # Ptr |-> (p_v))
  ** (sll p_v (x_data :: l1))
  ** (sll t l_new)
) ∨
(
forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l_new : (List Int)) (x_data : Int) (p_v : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH2 : (l = (x_data :: l_new))) (PreH3 : (p_v ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X) ”
  &&  emp
)

noncomputable def split_rec_which_implies_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (l_new : (List Int)) (x_data : Int) (p_v : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l) (l1) (l2)) X)) (PreH2 : (l = (x_data :: l_new))) (PreH3 : (p_v ≠ (0 : Int))) ,
  ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) ((List Int) × (List Int))) ((split_rec_rel (l_new) (l2) ((x_data :: l1)))) (reversepair)) X)

noncomputable def merge_sort_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (mergesortrec (l)) X)) ,
  ((( &( "q" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (sll x l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def merge_sort_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (mergesortrec (l)) X)) ,
  ((( &( "p" ) )) # Ptr |-> ((0 : Int)))
  ** (sll (0 : Int) (@List.nil Int))
  ** ((( &( "q" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (sll x l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def merge_sort_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (s1 : (List Int)) (s2 : (List Int)) (p_v : Int) (q_v : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit (List Int))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X)) ,
  ((( &( "p" ) )) # Ptr |-> (p_v))
  ** (sll p_v s1)
  ** ((( &( "q" ) )) # Ptr |-> (q_v))
  ** (sll q_v s2)
  ** ((( &( "x" ) )) # Ptr |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def merge_sort_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (mergesortrec (l)) X)) ,
  (sll (0 : Int) (@List.nil Int))
  ** (sll x l)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (mergesortrec_loc0)) X) ”
  &&  (sll x l)
) ∨
(
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (mergesortrec (l)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (mergesortrec_loc0)) X) ”
  &&  emp
)

noncomputable def merge_sort_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (mergesortrec (l)) X)) ,
  ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (mergesortrec_loc0)) X)

noncomputable def merge_sort_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (s1 : (List Int)) (s2 : (List Int)) (p_v : Int) (q_v : Int) ,
forall (PreH1 : (q_v ≠ (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit (List Int))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X)) ,
  (sll p_v s1)
  ** (sll q_v s2)
|--
  EX l1 : (List Int), EX l2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((mergesortrec (l1))) ((mergesortrec_loc1 (l2)))) X) ” &&
  “ (q_v ≠ (0 : Int)) ”
  &&  (sll p_v l1)
  ** (sll q_v l2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (s1 : (List Int)) (s2 : (List Int)) (q_v : Int) ,
forall (PreH1 : (q_v ≠ (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit (List Int))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((mergesortrec (s1))) ((mergesortrec_loc1 (s2)))) X) ”
  &&  emp
)

noncomputable def merge_sort_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (s1 : (List Int)) (s2 : (List Int)) (q_v : Int) ,
forall (PreH1 : (q_v ≠ (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit (List Int))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X)) ,
  ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((mergesortrec (s1))) ((mergesortrec_loc1 (s2)))) X)

noncomputable def merge_sort_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (q_v : Int) (l2 : (List Int)) (retval : Int) (l0 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((mergesortrec_loc1 (l2))) (l0)) X)) (PreH2 : (q_v ≠ (0 : Int))) ,
  (sll retval l0)
  ** (sll q_v l2)
|--
  EX l1 : (List Int), EX l2_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((mergesortrec (l2_2))) ((mergesortrec_loc2 (l1)))) X) ” &&
  “ (q_v ≠ (0 : Int)) ”
  &&  (sll retval l1)
  ** (sll q_v l2_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (q_v : Int) (l2 : (List Int)) (l0 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((mergesortrec_loc1 (l2))) (l0)) X)) (PreH2 : (q_v ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l0)))) X) ”
  &&  emp
)

noncomputable def merge_sort_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (q_v : Int) (l2 : (List Int)) (l0 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((mergesortrec_loc1 (l2))) (l0)) X)) (PreH2 : (q_v ≠ (0 : Int))) ,
  ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l0)))) X)

noncomputable def merge_sort_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (q_v : Int) (retval : Int) (l1 : (List Int)) (retval_2 : Int) (l0 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((mergesortrec_loc2 (l1))) (l0)) X)) (PreH2 : (q_v ≠ (0 : Int))) ,
  (sll retval_2 l0)
  ** (sll retval l1)
|--
  EX l1_2 : (List Int), EX l2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (l1_2) (l2)) X) ” &&
  “ (q_v ≠ (0 : Int)) ”
  &&  (sll retval l1_2)
  ** (sll retval_2 l2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (q_v : Int) (l1 : (List Int)) (l0 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((mergesortrec_loc2 (l1))) (l0)) X)) (PreH2 : (q_v ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (l1) (l0)) X) ”
  &&  emp
)

noncomputable def merge_sort_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (q_v : Int) (l1 : (List Int)) (l0 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((mergesortrec_loc2 (l1))) (l0)) X)) (PreH2 : (q_v ≠ (0 : Int))) ,
  ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (l1) (l0)) X)

noncomputable def merge_sort_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (q_v : Int) (retval : Int) (s3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s3)) X)) (PreH2 : (q_v ≠ (0 : Int))) ,
  (sll retval s3)
|--
  EX l0 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0)) X) ”
  &&  (sll retval l0)

noncomputable def merge_sort_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (s1 : (List Int)) (s2 : (List Int)) (p_v : Int) (q_v : Int) ,
forall (PreH1 : (q_v = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit (List Int))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X)) ,
  (sll p_v s1)
  ** (sll q_v s2)
|--
  EX l0 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0)) X) ”
  &&  (sll p_v l0)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (s1 : (List Int)) (s2 : (List Int)) (q_v : Int) ,
forall (PreH1 : (q_v = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit (List Int))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X)) ,
  (sll q_v s2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s1)) X) ”
  &&  emp
)

noncomputable def merge_sort_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (s1 : (List Int)) (s2 : (List Int)) (q_v : Int) ,
forall (PreH1 : (q_v = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit (List Int))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X)) ,
  (sll q_v s2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s1)) X) ”

noncomputable def merge_sort_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (s1 : (List Int)) (s2 : (List Int)) (q_v : Int) ,
forall (PreH1 : (q_v = (0 : Int))) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit (List Int))) (mergesortrec_loc0) ((maketuple (s1) (s2)))) X)) ,
  (sll q_v s2)
|--
  TT && emp 

noncomputable def merge_sort_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (mergesortrec (l)) X)) ,
  (sll x l)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (mergesortrec (l)) X) ”
  &&  (sll x l)

noncomputable def merge_sort_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (mergesortrec (l)) X)) ,
  (sll (0 : Int) (@List.nil Int))
  ** (sll x l)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (mergesortrec (l)) X) ”
  &&  (sll x l)

noncomputable def merge_sort_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (mergesortrec_loc0)) X)) ,
  ((( &( "q" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "p" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (sll x l)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rec_rel (l) ((@List.nil Int)) ((@List.nil Int)))) (mergesortrec_loc0)) X) ”
) ∨
(
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (mergesortrec_loc0)) X)) ,
  ((( &( "q" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "p" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (sll x l)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rec_rel (l) ((@List.nil Int)) ((@List.nil Int)))) (mergesortrec_loc0)) X) ”
)

noncomputable def merge_sort_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (mergesortrec_loc0)) X)) ,
  ((( &( "q" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "p" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (sll x l)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rec_rel (l) ((@List.nil Int)) ((@List.nil Int)))) (mergesortrec_loc0)) X) ”

noncomputable def merge_sort_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (mergesortrec_loc0)) X)) ,
  (sll x l)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rec_rel (l) ((@List.nil Int)) ((@List.nil Int)))) (mergesortrec_loc0)) X) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (mergesortrec_loc0)) X) ”
  &&  (sll x l)
  ** (sll (0 : Int) (@List.nil Int))
  ** (sll (0 : Int) (@List.nil Int))

noncomputable def merge_sort_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  merge_sort_partial_solve_wit_3_pure (programVariables := programVariables) -> merge_sort_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def merge_sort_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (p_v : Int) (q_v : Int) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((mergesortrec (l1))) ((mergesortrec_loc1 (l2)))) X)) (PreH2 : (q_v ≠ (0 : Int))) ,
  (sll p_v l1)
  ** (sll q_v l2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((mergesortrec (l1))) ((mergesortrec_loc1 (l2)))) X) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((mergesortrec (l1))) ((mergesortrec_loc1 (l2)))) X) ” &&
  “ (q_v ≠ (0 : Int)) ”
  &&  (sll p_v l1)
  ** (sll q_v l2)

noncomputable def merge_sort_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (q_v : Int) (retval : Int) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X)) (PreH2 : (q_v ≠ (0 : Int))) ,
  (sll retval l1)
  ** (sll q_v l2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((mergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X) ” &&
  “ (q_v ≠ (0 : Int)) ”
  &&  (sll q_v l2)
  ** (sll retval l1)

noncomputable def merge_sort_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (q_v : Int) (retval : Int) (retval_2 : Int) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (l1) (l2)) X)) (PreH2 : (q_v ≠ (0 : Int))) ,
  (sll retval l1)
  ** (sll retval_2 l2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (l1) (l2)) X) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (l1) (l2)) X) ” &&
  “ (q_v ≠ (0 : Int)) ”
  &&  (sll retval l1)
  ** (sll retval_2 l2)

noncomputable def merge_sort_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) ,
forall (PreH1 : (p = (0 : Int))) ,
  TT && emp 
|--
  (sll p (@List.nil Int))

noncomputable def merge_sort_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (q : Int) ,
forall (PreH1 : (q = (0 : Int))) ,
  TT && emp 
|--
  (sll q (@List.nil Int))

noncomputable def merge_sort3_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) (retval : Int) ,
forall (PreH1 : (retval = ((@Zlength Int) (l)))) (PreH2 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH3 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X)) ,
  (sll x l)
  ** ((( &( "q" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def merge_sort3_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) (retval : Int) ,
forall (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Int) (l)))) (PreH3 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X)) ,
  (sll x l)
  ** ((( &( "q" ) )) # Ptr |->_)
  ** ((( &( "p" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def merge_sort3_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) (retval : Int) ,
forall (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Int) (l)))) (PreH3 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X)) ,
  ((( &( "p" ) )) # Ptr |-> ((0 : Int)))
  ** (sll (0 : Int) (@List.nil Int))
  ** (sll x l)
  ** ((( &( "q" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def merge_sort3_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) (retval : Int) ,
forall (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Int) (l)))) (PreH3 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X)) ,
  (sll (0 : Int) (@List.nil Int))
  ** (sll x l)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (gmergesortrec_loc0)) X) ” &&
  “ (retval > 8) ” &&
  “ (retval = ((@Zlength Int) (l))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ”
  &&  (sll x l)
) ∨
(
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) ,
forall (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Int) (l)))) (PreH3 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (gmergesortrec_loc0)) X) ”
  &&  emp
)

noncomputable def merge_sort3_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) ,
forall (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Int) (l)))) (PreH3 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X)) ,
  ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (gmergesortrec_loc0)) X)

noncomputable def merge_sort3_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (s1 : (List Int)) (s2 : (List Int)) (p_v : Int) (q_v : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit (List Int))) (gmergesortrec_loc0) ((maketuple (s1) (s2)))) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  (sll p_v s1)
  ** (sll q_v s2)
|--
  EX l1 : (List Int), EX l2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X) ” &&
  “ (retval > 8) ” &&
  “ (retval = ((@Zlength Int) (l))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ”
  &&  (sll p_v l1)
  ** (sll q_v l2)
) ∨
(
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (s1 : (List Int)) (s2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit (List Int))) (gmergesortrec_loc0) ((maketuple (s1) (s2)))) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (s1))) ((gmergesortrec_loc1 (s2)))) X) ”
  &&  emp
)

noncomputable def merge_sort3_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (s1 : (List Int)) (s2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit (List Int))) (gmergesortrec_loc0) ((maketuple (s1) (s2)))) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (s1))) ((gmergesortrec_loc1 (s2)))) X)

noncomputable def merge_sort3_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (q_v : Int) (l2 : (List Int)) (retval_2 : Int) (l0 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((gmergesortrec_loc1 (l2))) (l0)) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  (sll retval_2 l0)
  ** (sll q_v l2)
|--
  EX l1 : (List Int), EX l2_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l2_2))) ((mergesortrec_loc2 (l1)))) X) ” &&
  “ (retval > 8) ” &&
  “ (retval = ((@Zlength Int) (l))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ”
  &&  (sll retval_2 l1)
  ** (sll q_v l2_2)
) ∨
(
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (l2 : (List Int)) (l0 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((gmergesortrec_loc1 (l2))) (l0)) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l0)))) X) ”
  &&  emp
)

noncomputable def merge_sort3_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (l2 : (List Int)) (l0 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((gmergesortrec_loc1 (l2))) (l0)) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l0)))) X)

noncomputable def merge_sort3_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (retval_2 : Int) (l1 : (List Int)) (retval_3 : Int) (l0 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((mergesortrec_loc2 (l1))) (l0)) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  (sll retval_3 l0)
  ** (sll retval_2 l1)
|--
  EX l1_2 : (List Int), EX l2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (l1_2) (l2)) X) ” &&
  “ (retval > 8) ” &&
  “ (retval = ((@Zlength Int) (l))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ”
  &&  (sll retval_2 l1_2)
  ** (sll retval_3 l2)
) ∨
(
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (l1 : (List Int)) (l0 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((mergesortrec_loc2 (l1))) (l0)) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (l1) (l0)) X) ”
  &&  emp
)

noncomputable def merge_sort3_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (l1 : (List Int)) (l0 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (List Int))) ((mergesortrec_loc2 (l1))) (l0)) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (l1) (l0)) X)

noncomputable def merge_sort3_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (retval_2 : Int) (s3 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (s3)) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  (sll retval_2 s3)
|--
  EX l0 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0)) X) ”
  &&  (sll retval_2 l0)

noncomputable def merge_sort3_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (retval_2 : Int) (l0 : (List Int)) ,
forall (PreH1 : (Permutation l l0)) (PreH2 : (incr l0)) (PreH3 : (retval <= 8)) (PreH4 : (retval = ((@Zlength Int) (l)))) (PreH5 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH6 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X)) ,
  (sll retval_2 l0)
|--
  EX l0_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0_2)) X) ”
  &&  (sll retval_2 l0_2)
) ∨
(
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (l0 : (List Int)) ,
forall (PreH1 : (Permutation l l0)) (PreH2 : (incr l0)) (PreH3 : (retval <= 8)) (PreH4 : (retval = ((@Zlength Int) (l)))) (PreH5 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH6 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0)) X) ”
  &&  emp
)

noncomputable def merge_sort3_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (l0 : (List Int)) ,
forall (PreH1 : (Permutation l l0)) (PreH2 : (incr l0)) (PreH3 : (retval <= 8)) (PreH4 : (retval = ((@Zlength Int) (l)))) (PreH5 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH6 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X)) ,
  ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0)) X)

noncomputable def merge_sort3_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X)) ,
  (sll x l)
|--
  “ (((@Zlength Int) (l)) <= INT_MAX) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X) ”
  &&  (sll x l)

noncomputable def merge_sort3_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) (retval : Int) ,
forall (PreH1 : (retval <= 8)) (PreH2 : (retval = ((@Zlength Int) (l)))) (PreH3 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X)) ,
  (sll x l)
|--
  “ (retval <= 8) ” &&
  “ (retval = ((@Zlength Int) (l))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X) ”
  &&  (sll x l)

noncomputable def merge_sort3_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) (retval : Int) ,
forall (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Int) (l)))) (PreH3 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X)) ,
  (sll x l)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (retval > 8) ” &&
  “ (retval = ((@Zlength Int) (l))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X) ”
  &&  (sll x l)

noncomputable def merge_sort3_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) (retval : Int) ,
forall (PreH1 : (retval > 8)) (PreH2 : (retval = ((@Zlength Int) (l)))) (PreH3 : (((@Zlength Int) (l)) <= INT_MAX)) (PreH4 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X)) ,
  (sll (0 : Int) (@List.nil Int))
  ** (sll x l)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (retval > 8) ” &&
  “ (retval = ((@Zlength Int) (l))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l)) X) ”
  &&  (sll x l)

noncomputable def merge_sort3_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) (retval : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (gmergesortrec_loc0)) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  ((( &( "q" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "p" ) )) # Ptr |-> ((0 : Int)))
  ** (sll x l)
  ** ((( &( "x" ) )) # Ptr |-> (x))
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rec_rel (l) ((@List.nil Int)) ((@List.nil Int)))) (gmergesortrec_loc0)) X) ”
) ∨
(
forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) (retval : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (gmergesortrec_loc0)) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  ((( &( "q" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "p" ) )) # Ptr |-> ((0 : Int)))
  ** (sll x l)
  ** ((( &( "x" ) )) # Ptr |-> (x))
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rec_rel (l) ((@List.nil Int)) ((@List.nil Int)))) (gmergesortrec_loc0)) X) ”
)

noncomputable def merge_sort3_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) (retval : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (gmergesortrec_loc0)) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  ((( &( "q" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "p" ) )) # Ptr |-> ((0 : Int)))
  ** (sll x l)
  ** ((( &( "x" ) )) # Ptr |-> (x))
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rec_rel (l) ((@List.nil Int)) ((@List.nil Int)))) (gmergesortrec_loc0)) X) ”

noncomputable def merge_sort3_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (x : Int) (retval : Int) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (gmergesortrec_loc0)) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  (sll x l)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rec_rel (l) ((@List.nil Int)) ((@List.nil Int)))) (gmergesortrec_loc0)) X) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (List Int)) ((split_rel (l))) (gmergesortrec_loc0)) X) ” &&
  “ (retval > 8) ” &&
  “ (retval = ((@Zlength Int) (l))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ”
  &&  (sll x l)
  ** (sll (0 : Int) (@List.nil Int))
  ** (sll (0 : Int) (@List.nil Int))

noncomputable def merge_sort3_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  merge_sort3_partial_solve_wit_5_pure (programVariables := programVariables) -> merge_sort3_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def merge_sort3_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (p_v : Int) (q_v : Int) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  (sll p_v l1)
  ** (sll q_v l2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l1))) ((gmergesortrec_loc1 (l2)))) X) ” &&
  “ (retval > 8) ” &&
  “ (retval = ((@Zlength Int) (l))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ”
  &&  (sll p_v l1)
  ** (sll q_v l2)

noncomputable def merge_sort3_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (q_v : Int) (retval_2 : Int) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  (sll retval_2 l1)
  ** (sll q_v l2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (List Int)) ((gmergesortrec (l2))) ((mergesortrec_loc2 (l1)))) X) ” &&
  “ (retval > 8) ” &&
  “ (retval = ((@Zlength Int) (l))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ”
  &&  (sll q_v l2)
  ** (sll retval_2 l1)

noncomputable def merge_sort3_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : ((List Int) -> (Unit -> Prop))) (retval : Int) (retval_2 : Int) (retval_3 : Int) (l1 : (List Int)) (l2 : (List Int)) ,
forall (PreH1 : ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (l1) (l2)) X)) (PreH2 : (retval > 8)) (PreH3 : (retval = ((@Zlength Int) (l)))) (PreH4 : (((@Zlength Int) (l)) <= INT_MAX)) ,
  (sll retval_2 l1)
  ** (sll retval_3 l2)
|--
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (l1) (l2)) X) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (merge_rel (l1) (l2)) X) ” &&
  “ (retval > 8) ” &&
  “ (retval = ((@Zlength Int) (l))) ” &&
  “ (((@Zlength Int) (l)) <= INT_MAX) ”
  &&  (sll retval_2 l1)
  ** (sll retval_3 l2)

noncomputable def merge_sort3_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (p : Int) ,
forall (PreH1 : (p = (0 : Int))) ,
  TT && emp 
|--
  (sll p (@List.nil Int))

noncomputable def merge_sort3_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (q : Int) ,
forall (PreH1 : (q = (0 : Int))) ,
  TT && emp 
|--
  (sll q (@List.nil Int))

noncomputable def merge_sort3_low_level_spec_entail_low_level_spec_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (B : Type) (l : (List Int)) (c : ((List Int) -> ( MonadLib.StateRelMonad.M  Unit (B)))) (X : ((B) -> (Unit -> Prop))) (x : Int) ,
  (“ (((@Zlength Int) (l)) <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (B)) ((gmergesortrec (l))) (c)) X) ”
  &&  (sll x l))
|--
  EX l_2 : (List Int),
  EX X_2 : ((List Int) -> (Unit -> Prop)),
  (“ (((@Zlength Int) (l_2)) <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l_2)) X_2) ”
  &&  (sll x l_2))
  **
  (ALL retval : Int,
  (EX l0_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0_2)) X_2) ”
  &&  (sll retval l0_2))
  -*
  (EX l0 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (B))) (c) (l0)) X) ”
  &&  (sll retval l0)))

noncomputable def merge_sort3_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (x : Int) ,
  (“ (((@Zlength Int) (l)) <= INT_MAX) ”
  &&  (sll x l))
|--
  EX l_2 : (List Int),
  EX X : ((List Int) -> (Unit -> Prop)),
  (“ (((@Zlength Int) (l_2)) <= INT_MAX) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l_2)) X) ”
  &&  (sll x l_2))
  **
  (ALL retval : Int,
  (EX l0_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0_2)) X) ”
  &&  (sll retval l0_2))
  -*
  (EX l0 : (List Int),
  “ (Permutation l l0) ” &&
  “ (incr l0) ”
  &&  (sll retval l0)))

noncomputable def merge_sort2_low_level_spec_entail_low_level_spec_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (B : Type) (l : (List Int)) (c : ((List Int) -> ( MonadLib.StateRelMonad.M  Unit (B)))) (X : ((B) -> (Unit -> Prop))) (x : Int) ,
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (B)) ((gmergesortrec (l))) (c)) X) ”
  &&  (sll x l))
|--
  EX l_2 : (List Int),
  EX X_2 : ((List Int) -> (Unit -> Prop)),
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l_2)) X_2) ”
  &&  (sll x l_2))
  **
  (ALL retval : Int,
  (EX l0_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0_2)) X_2) ”
  &&  (sll retval l0_2))
  -*
  (EX l0 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (B))) (c) (l0)) X) ”
  &&  (sll retval l0)))

noncomputable def merge_sort2_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (x : Int) ,
  ((sll x l))
|--
  EX l_2 : (List Int),
  EX X : ((List Int) -> (Unit -> Prop)),
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (gmergesortrec (l_2)) X) ”
  &&  (sll x l_2))
  **
  (ALL retval : Int,
  (EX l0_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0_2)) X) ”
  &&  (sll retval l0_2))
  -*
  (EX l0 : (List Int),
  “ (Permutation l l0) ” &&
  “ (incr l0) ”
  &&  (sll retval l0)))

noncomputable def merge_sort_low_level_spec_entail_low_level_spec_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (B : Type) (l : (List Int)) (c : ((List Int) -> ( MonadLib.StateRelMonad.M  Unit (B)))) (X : ((B) -> (Unit -> Prop))) (x : Int) ,
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ (List Int) (B)) ((mergesortrec (l))) (c)) X) ”
  &&  (sll x l))
|--
  EX l_2 : (List Int),
  EX X_2 : ((List Int) -> (Unit -> Prop)),
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (mergesortrec (l_2)) X_2) ”
  &&  (sll x l_2))
  **
  (ALL retval : Int,
  (EX l0_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0_2)) X_2) ”
  &&  (sll retval l0_2))
  -*
  (EX l0 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf (List Int) ( MonadLib.StateRelMonad.M  Unit (B))) (c) (l0)) X) ”
  &&  (sll retval l0)))

noncomputable def merge_sort_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (x : Int) ,
  ((sll x l))
|--
  EX l_2 : (List Int),
  EX X : ((List Int) -> (Unit -> Prop)),
  (“ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) (mergesortrec (l_2)) X) ”
  &&  (sll x l_2))
  **
  (ALL retval : Int,
  (EX l0_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec Unit (List Int)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ (List Int)) (l0_2)) X) ”
  &&  (sll retval l0_2))
  -*
  (EX l0 : (List Int),
  “ (Permutation l l0) ” &&
  “ (incr l0) ”
  &&  (sll retval l0)))

noncomputable def split_rec_low_level_spec_entail_low_level_spec_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (B : Type) (l : (List Int)) (l1 : (List Int)) (l2 : (List Int)) (c : (((List Int) × (List Int)) -> ( MonadLib.StateRelMonad.M  Unit (B)))) (X : ((B) -> (Unit -> Prop))) (x : Int) (p : Int) (q : Int) ,
  (EX p_v : Int, EX q_v : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int)) (B)) ((split_rec_rel (l) (l1) (l2))) (c)) X) ”
  &&  (sll x l)
  ** ((p) # Ptr |-> (p_v))
  ** (sll p_v l1)
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v l2))
|--
  EX l_2 : (List Int),
  EX l1_2 : (List Int),
  EX l2_2 : (List Int),
  EX X_2 : (((List Int) × (List Int)) -> (Unit -> Prop)),
  (EX p_v_3 : Int, EX q_v_3 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l_2) (l1_2) (l2_2)) X_2) ”
  &&  (sll x l_2)
  ** ((p) # Ptr |-> (p_v_3))
  ** (sll p_v_3 l1_2)
  ** ((q) # Ptr |-> (q_v_3))
  ** (sll q_v_3 l2_2))
  **
  (  (EX s1_2 : (List Int), EX s2_2 : (List Int), EX p_v_4 : Int, EX q_v_4 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (s1_2) (s2_2)))) X_2) ”
  &&  ((p) # Ptr |-> (p_v_4))
  ** (sll p_v_4 s1_2)
  ** ((q) # Ptr |-> (q_v_4))
  ** (sll q_v_4 s2_2))
  -*
  (EX s1 : (List Int), EX s2 : (List Int), EX p_v_2 : Int, EX q_v_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit (B)) (@MonadLib.StateRelMonad.ATrue Unit) ((@applyf ((List Int) × (List Int)) ( MonadLib.StateRelMonad.M  Unit (B))) (c) ((maketuple (s1) (s2)))) X) ”
  &&  ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 s1)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 s2)))

noncomputable def split_rec_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sll_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (X : (((List Int) × (List Int)) -> (Unit -> Prop))) (x : Int) (p : Int) (q : Int) ,
  (EX p_v : Int, EX q_v : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rel (l)) X) ”
  &&  (sll x l)
  ** ((p) # Ptr |-> (p_v))
  ** (sll p_v (@List.nil Int))
  ** ((q) # Ptr |-> (q_v))
  ** (sll q_v (@List.nil Int)))
|--
  EX l_2 : (List Int),
  EX l1 : (List Int),
  EX l2 : (List Int),
  EX X_2 : (((List Int) × (List Int)) -> (Unit -> Prop)),
  (EX p_v_3 : Int, EX q_v_3 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) (split_rec_rel (l_2) (l1) (l2)) X_2) ”
  &&  (sll x l_2)
  ** ((p) # Ptr |-> (p_v_3))
  ** (sll p_v_3 l1)
  ** ((q) # Ptr |-> (q_v_3))
  ** (sll q_v_3 l2))
  **
  (  (EX s1_2 : (List Int), EX s2_2 : (List Int), EX p_v_4 : Int, EX q_v_4 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (s1_2) (s2_2)))) X_2) ”
  &&  ((p) # Ptr |-> (p_v_4))
  ** (sll p_v_4 s1_2)
  ** ((q) # Ptr |-> (q_v_4))
  ** (sll q_v_4 s2_2))
  -*
  (EX s1 : (List Int), EX s2 : (List Int), EX p_v_2 : Int, EX q_v_2 : Int,
  “ ((@MonadLib.StateRelMonad.safeExec Unit ((List Int) × (List Int))) (@MonadLib.StateRelMonad.ATrue Unit) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  Unit) _ ((List Int) × (List Int))) ((maketuple (s1) (s2)))) X) ”
  &&  ((p) # Ptr |-> (p_v_2))
  ** (sll p_v_2 s1)
  ** ((q) # Ptr |-> (q_v_2))
  ** (sll q_v_2 s2)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_merge_safety_wit_1 : merge_safety_wit_1 (programVariables := programVariables)
  proof_of_merge_safety_wit_2 : merge_safety_wit_2 (programVariables := programVariables)
  proof_of_merge_safety_wit_3 : merge_safety_wit_3 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_1 : merge_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_2 : merge_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_3 : merge_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_merge_partial_solve_wit_4 : merge_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_merge_which_implies_wit_1 : merge_which_implies_wit_1 (programVariables := programVariables)
  proof_of_merge_which_implies_wit_2 : merge_which_implies_wit_2 (programVariables := programVariables)
  proof_of_split_rec_safety_wit_1 : split_rec_safety_wit_1 (programVariables := programVariables)
  proof_of_split_rec_partial_solve_wit_1 : split_rec_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_split_rec_partial_solve_wit_2 : split_rec_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_split_rec_partial_solve_wit_3 : split_rec_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_split_rec_which_implies_wit_1 : split_rec_which_implies_wit_1 (programVariables := programVariables)
  proof_of_merge_sort_safety_wit_1 : merge_sort_safety_wit_1 (programVariables := programVariables)
  proof_of_merge_sort_safety_wit_2 : merge_sort_safety_wit_2 (programVariables := programVariables)
  proof_of_merge_sort_safety_wit_3 : merge_sort_safety_wit_3 (programVariables := programVariables)
  proof_of_merge_sort_return_wit_1 : merge_sort_return_wit_1 (programVariables := programVariables)
  proof_of_merge_sort_partial_solve_wit_1 : merge_sort_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_merge_sort_partial_solve_wit_2 : merge_sort_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_merge_sort_partial_solve_wit_3 : merge_sort_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_merge_sort_partial_solve_wit_4 : merge_sort_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_merge_sort_partial_solve_wit_5 : merge_sort_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_merge_sort_partial_solve_wit_6 : merge_sort_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_merge_sort_which_implies_wit_1 : merge_sort_which_implies_wit_1 (programVariables := programVariables)
  proof_of_merge_sort_which_implies_wit_2 : merge_sort_which_implies_wit_2 (programVariables := programVariables)
  proof_of_merge_sort3_safety_wit_1 : merge_sort3_safety_wit_1 (programVariables := programVariables)
  proof_of_merge_sort3_safety_wit_2 : merge_sort3_safety_wit_2 (programVariables := programVariables)
  proof_of_merge_sort3_safety_wit_3 : merge_sort3_safety_wit_3 (programVariables := programVariables)
  proof_of_merge_sort3_return_wit_1 : merge_sort3_return_wit_1 (programVariables := programVariables)
  proof_of_merge_sort3_partial_solve_wit_1 : merge_sort3_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_merge_sort3_partial_solve_wit_2 : merge_sort3_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_merge_sort3_partial_solve_wit_3 : merge_sort3_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_merge_sort3_partial_solve_wit_4 : merge_sort3_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_merge_sort3_partial_solve_wit_5 : merge_sort3_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_merge_sort3_partial_solve_wit_6 : merge_sort3_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_merge_sort3_partial_solve_wit_7 : merge_sort3_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_merge_sort3_partial_solve_wit_8 : merge_sort3_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_merge_sort3_which_implies_wit_1 : merge_sort3_which_implies_wit_1 (programVariables := programVariables)
  proof_of_merge_sort3_which_implies_wit_2 : merge_sort3_which_implies_wit_2 (programVariables := programVariables)
  proof_of_merge_entail_wit_1 : merge_entail_wit_1 (programVariables := programVariables)
  proof_of_merge_entail_wit_2_1 : merge_entail_wit_2_1 (programVariables := programVariables)
  proof_of_merge_entail_wit_2_2 : merge_entail_wit_2_2 (programVariables := programVariables)
  proof_of_merge_return_wit_1 : merge_return_wit_1 (programVariables := programVariables)
  proof_of_merge_return_wit_2 : merge_return_wit_2 (programVariables := programVariables)
  proof_of_merge_which_implies_wit_3 : merge_which_implies_wit_3 (programVariables := programVariables)
  proof_of_split_rec_return_wit_1 : split_rec_return_wit_1 (programVariables := programVariables)
  proof_of_split_rec_return_wit_2 : split_rec_return_wit_2 (programVariables := programVariables)
  proof_of_split_rec_which_implies_wit_2 : split_rec_which_implies_wit_2 (programVariables := programVariables)
  proof_of_merge_sort_entail_wit_1 : merge_sort_entail_wit_1 (programVariables := programVariables)
  proof_of_merge_sort_entail_wit_2 : merge_sort_entail_wit_2 (programVariables := programVariables)
  proof_of_merge_sort_entail_wit_3 : merge_sort_entail_wit_3 (programVariables := programVariables)
  proof_of_merge_sort_entail_wit_4 : merge_sort_entail_wit_4 (programVariables := programVariables)
  proof_of_merge_sort_return_wit_2 : merge_sort_return_wit_2 (programVariables := programVariables)
  proof_of_merge_sort_partial_solve_wit_3_pure : merge_sort_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_merge_sort3_entail_wit_1 : merge_sort3_entail_wit_1 (programVariables := programVariables)
  proof_of_merge_sort3_entail_wit_2 : merge_sort3_entail_wit_2 (programVariables := programVariables)
  proof_of_merge_sort3_entail_wit_3 : merge_sort3_entail_wit_3 (programVariables := programVariables)
  proof_of_merge_sort3_entail_wit_4 : merge_sort3_entail_wit_4 (programVariables := programVariables)
  proof_of_merge_sort3_return_wit_2 : merge_sort3_return_wit_2 (programVariables := programVariables)
  proof_of_merge_sort3_partial_solve_wit_5_pure : merge_sort3_partial_solve_wit_5_pure (programVariables := programVariables)
  proof_of_merge_sort3_low_level_spec_entail_low_level_spec_aux : merge_sort3_low_level_spec_entail_low_level_spec_aux (programVariables := programVariables)
  proof_of_merge_sort3_low_level_spec_entail_high_level_spec : merge_sort3_low_level_spec_entail_high_level_spec (programVariables := programVariables)
  proof_of_merge_sort2_low_level_spec_entail_low_level_spec_aux : merge_sort2_low_level_spec_entail_low_level_spec_aux (programVariables := programVariables)
  proof_of_merge_sort2_low_level_spec_entail_high_level_spec : merge_sort2_low_level_spec_entail_high_level_spec (programVariables := programVariables)
  proof_of_merge_sort_low_level_spec_entail_low_level_spec_aux : merge_sort_low_level_spec_entail_low_level_spec_aux (programVariables := programVariables)
  proof_of_merge_sort_low_level_spec_entail_high_level_spec : merge_sort_low_level_spec_entail_high_level_spec (programVariables := programVariables)
  proof_of_split_rec_low_level_spec_entail_low_level_spec_aux : split_rec_low_level_spec_entail_low_level_spec_aux (programVariables := programVariables)
  proof_of_split_rec_low_level_spec_entail_high_level_spec : split_rec_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.QCP_demos_human.sll_merge_rel_goal
