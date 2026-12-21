import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program_spec
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program
import MonadLib.MonadErr.monadesafe_lib
import SimpleC.EE.QCP_demos_LLM.sll_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_append_raw_rel_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_free_rel_lib
import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program
open MonadLib
open SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance glibc_slist_multi_merge_rel_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def glibc_slist_clean_multi_merge_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (y))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (y))
  ** ((( &( "y" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x = (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (z))
  ** ((( &( "y" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |-> (y))
  ** ((( &( "x" ) )) # Ptr |-> (y))
  ** ((( &( "y" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((( &( "take_y" ) )) # Int |->_)
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "cursor" ) )) # Ptr |-> (x))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH2 : (cursor ≠ (0 : Int))) (PreH3 : (y ≠ (0 : Int))) (PreH4 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH2 : (cursor ≠ (0 : Int))) (PreH3 : (x ≠ (0 : Int))) (PreH4 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH3 : (cursor ≠ (0 : Int))) (PreH4 : (x ≠ (0 : Int))) (PreH5 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (y_2 = (0 : Int))) (PreH2 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH3 : (cursor ≠ (0 : Int))) (PreH4 : (y ≠ (0 : Int))) (PreH5 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (y = (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (y_2 = (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (y_2 ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (y_2 ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y_2 = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (y_2 = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (y_2 ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (y ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (y = (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (y_2 = (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (y_2 ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (y_2 = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y_2 = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y_2 = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (y_2 = (0 : Int))) (PreH3 : (ty ≠ (0 : Int))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y_2 = (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH7 : (cursor ≠ (0 : Int))) (PreH8 : (y ≠ (0 : Int))) (PreH9 : (x = (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (y = (0 : Int))) (PreH3 : (ty ≠ (0 : Int))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y = (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH7 : (cursor ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) ,
  ((( &( "cursor" ) )) # Ptr |-> (cursor))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (y ≠ (0 : Int))) (PreH5 : (ty ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (y_2 ≠ (0 : Int))) (PreH5 : (ty ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y_2))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_3))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (z ≠ (0 : Int))) (PreH7 : (y = (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_2))
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (z ≠ (0 : Int))) (PreH7 : (y_2 = (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_2))
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y_2 = (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_2 = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (y ≠ (0 : Int))) (PreH12 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y = (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_2))
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (z = (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y_2))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_3))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (z = (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y))
  ** ((( &( "take_y" ) )) # Int |-> (ty))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ False ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (z = (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y))
  ** ((( &( "take_y" ) )) # Int |-> (1))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (z = (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y_2))
  ** ((( &( "take_y" ) )) # Int |-> (1))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_3))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y = (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y_2 = (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_2 = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (y ≠ (0 : Int))) (PreH12 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (1))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (1))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (z ≠ (0 : Int))) (PreH7 : (y_2 = (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (1))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty = (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l4 = (x_3 :: l0))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (ty = (0 : Int))) (PreH6 : (z ≠ (0 : Int))) (PreH7 : (y = (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (z))
  ** ((( &( "take_y" ) )) # Int |-> (1))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ((( &( "z" ) )) # Ptr |-> (y_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (y_2 ≠ (0 : Int))) (PreH5 : (ty ≠ (0 : Int))) (PreH6 : (y_2 ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y_2))
  ** ((( &( "take_y" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ((( &( "y" ) )) # Ptr |-> (y_3))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (ty ≠ (0 : Int))) (PreH2 : (l2 = (x_4 :: l0_2))) (PreH3 : (l3 = (x_3 :: l0))) (PreH4 : (y ≠ (0 : Int))) (PreH5 : (ty ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "cursor" ) )) # Ptr |-> (y))
  ** ((( &( "take_y" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ((( &( "x" ) )) # Ptr |-> (x_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ((( &( "y" ) )) # Ptr |-> (y_2))
  ** ((( &( "z" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def glibc_slist_clean_multi_merge_entail_wit_1_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  y y l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  (0 : Int) l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop ((@List.nil Int)) (l2) ((@List.nil Int)) (l3))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (l1 = (@List.nil Int)) ”
  &&  emp
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_1_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop ((@List.nil Int)) (l2) ((@List.nil Int)) (l3))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ”

noncomputable def glibc_slist_clean_multi_merge_entail_wit_1_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  “ (l1 = (@List.nil Int)) ”

noncomputable def glibc_slist_clean_multi_merge_entail_wit_1_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  TT && emp 

noncomputable def glibc_slist_clean_multi_merge_entail_wit_1_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x x l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  TT && emp 
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop ((@List.nil Int)) (l1) (l2) (l3))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_1_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) ,
forall (PreH1 : (x ≠ (0 : Int))) (PreH2 : (x ≠ (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop ((@List.nil Int)) (l1) (l2) (l3))) (glibc_slist_clean_multi_merge_M_loop_end)) X)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (z = (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l3 = (x_3 :: l0))) (PreH9 : (z = (0 : Int))) (PreH10 : (ty = (0 : Int))) (PreH11 : (y ≠ (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (x ≠ (0 : Int))) (PreH15 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l1_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) (l0) ((@List.nil Int)))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (z = (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y_2 ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_4 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_4 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l3 = (x_3 :: l0))) (PreH9 : (z = (0 : Int))) (PreH10 : (ty = (0 : Int))) (PreH11 : (y_2 ≠ (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (y ≠ (0 : Int))) (PreH15 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) (l0) ((@List.nil Int)))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (y = (0 : Int))) (PreH7 : (ty ≠ (0 : Int))) (PreH8 : (z ≠ (0 : Int))) (PreH9 : (y = (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) (PreH13 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l4 = (x_3 :: l0))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (y = (0 : Int))) (PreH11 : (ty ≠ (0 : Int))) (PreH12 : (z ≠ (0 : Int))) (PreH13 : (y = (0 : Int))) (PreH14 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH15 : (cursor ≠ (0 : Int))) (PreH16 : (x ≠ (0 : Int))) (PreH17 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (ty ≠ (0 : Int))) (PreH8 : (z ≠ (0 : Int))) (PreH9 : (y_2 = (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (y ≠ (0 : Int))) (PreH13 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_4 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_4 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l4 = (x_3 :: l0))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (y_2 = (0 : Int))) (PreH11 : (ty ≠ (0 : Int))) (PreH12 : (z ≠ (0 : Int))) (PreH13 : (y_2 = (0 : Int))) (PreH14 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH15 : (cursor ≠ (0 : Int))) (PreH16 : (y ≠ (0 : Int))) (PreH17 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l4 = (x_3 :: l0))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (ty = (0 : Int))) (PreH11 : (y ≠ (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (x ≠ (0 : Int))) (PreH15 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
|--
  EX l1_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) (l3) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y_2 ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_4 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_4 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l4 = (x_3 :: l0))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (ty = (0 : Int))) (PreH11 : (y_2 ≠ (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (y ≠ (0 : Int))) (PreH15 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) (l3) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_2 = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (y ≠ (0 : Int))) (PreH12 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_4 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_4 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l4 = (x_3 :: l0))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (ty = (0 : Int))) (PreH11 : (z ≠ (0 : Int))) (PreH12 : (y_2 = (0 : Int))) (PreH13 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH14 : (cursor ≠ (0 : Int))) (PreH15 : (y ≠ (0 : Int))) (PreH16 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l4 = (x_3 :: l0))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (ty = (0 : Int))) (PreH11 : (z ≠ (0 : Int))) (PreH12 : (y = (0 : Int))) (PreH13 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH14 : (cursor ≠ (0 : Int))) (PreH15 : (x ≠ (0 : Int))) (PreH16 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (y_2 ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (y_2 ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_4 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_4 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l3 = (x_3 :: l0))) (PreH9 : (y_2 ≠ (0 : Int))) (PreH10 : (ty ≠ (0 : Int))) (PreH11 : (y_2 ≠ (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (y ≠ (0 : Int))) (PreH15 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) (l0) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_3 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_3 l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (l2 = (x_4 :: l0_2))) (PreH8 : (l3 = (x_3 :: l0))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (ty ≠ (0 : Int))) (PreH11 : (y ≠ (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (x ≠ (0 : Int))) (PreH15 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
|--
  EX l1_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) (l0) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (z = (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = (0 : Int))) (PreH4 : (ty = (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l3 = (x_3 :: l0))) (PreH7 : (z = (0 : Int))) (PreH8 : (ty = (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) (PreH13 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l1_2 : (List Int),
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) ((x_3 :: (@List.nil Int))) (l0) ((@List.nil Int)))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (z = (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y_2 ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = (0 : Int))) (PreH4 : (ty = (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l3 = (x_3 :: l0))) (PreH7 : (z = (0 : Int))) (PreH8 : (ty = (0 : Int))) (PreH9 : (y_2 ≠ (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (y ≠ (0 : Int))) (PreH13 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) ((x_3 :: (@List.nil Int))) (l0) ((@List.nil Int)))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (y = (0 : Int))) (PreH7 : (ty ≠ (0 : Int))) (PreH8 : (z ≠ (0 : Int))) (PreH9 : (y = (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) (PreH13 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = (0 : Int))) (PreH4 : (ty ≠ (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l4 = (x_3 :: l0))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y = (0 : Int))) (PreH9 : (ty ≠ (0 : Int))) (PreH10 : (z ≠ (0 : Int))) (PreH11 : (y = (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (x ≠ (0 : Int))) (PreH15 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int),
  “ (z ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) ((x_3 :: (@List.nil Int))) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : (ty ≠ (0 : Int))) (PreH8 : (z ≠ (0 : Int))) (PreH9 : (y_2 = (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (y ≠ (0 : Int))) (PreH13 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = (0 : Int))) (PreH4 : (ty ≠ (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l4 = (x_3 :: l0))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_2 = (0 : Int))) (PreH9 : (ty ≠ (0 : Int))) (PreH10 : (z ≠ (0 : Int))) (PreH11 : (y_2 = (0 : Int))) (PreH12 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH13 : (cursor ≠ (0 : Int))) (PreH14 : (y ≠ (0 : Int))) (PreH15 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (z ≠ (0 : Int)) ” &&
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) ((x_3 :: (@List.nil Int))) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = (0 : Int))) (PreH4 : (ty = (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l4 = (x_3 :: l0))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (ty = (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) (PreH13 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
|--
  EX l1_2 : (List Int),
  “ (z ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) ((x_3 :: (@List.nil Int))) (l3) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (y_2 ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = (0 : Int))) (PreH4 : (ty = (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l4 = (x_3 :: l0))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (ty = (0 : Int))) (PreH9 : (y_2 ≠ (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (y ≠ (0 : Int))) (PreH13 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (z ≠ (0 : Int)) ” &&
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) ((x_3 :: (@List.nil Int))) (l3) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y_2 = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (y ≠ (0 : Int))) (PreH12 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = (0 : Int))) (PreH4 : (ty = (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l4 = (x_3 :: l0))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (ty = (0 : Int))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (y_2 = (0 : Int))) (PreH11 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH12 : (cursor ≠ (0 : Int))) (PreH13 : (y ≠ (0 : Int))) (PreH14 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (z ≠ (0 : Int)) ” &&
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) ((x_3 :: (@List.nil Int))) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l4 = (x_3 :: l0))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (ty = (0 : Int))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (y = (0 : Int))) (PreH9 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH10 : (cursor ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = (0 : Int))) (PreH4 : (ty = (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l4 = (x_3 :: l0))) (PreH7 : (z ≠ (0 : Int))) (PreH8 : (ty = (0 : Int))) (PreH9 : (z ≠ (0 : Int))) (PreH10 : (y = (0 : Int))) (PreH11 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH12 : (cursor ≠ (0 : Int))) (PreH13 : (x ≠ (0 : Int))) (PreH14 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (z))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX l1_2 : (List Int),
  “ (z ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) ((x_3 :: (@List.nil Int))) ((@List.nil Int)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 z l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_4 : Int) ,
forall (PreH1 : (y_4 = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (y_2 ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (y_2 ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (y ≠ (0 : Int))) (PreH11 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = (0 : Int))) (PreH4 : (ty ≠ (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l3 = (x_3 :: l0))) (PreH7 : (y_2 ≠ (0 : Int))) (PreH8 : (ty ≠ (0 : Int))) (PreH9 : (y_2 ≠ (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (y ≠ (0 : Int))) (PreH13 : (x = (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l1_3 : (List Int),
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (l1 = (@List.nil Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) ((x_3 :: (@List.nil Int))) (l0) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y_2 l1_3)
)

noncomputable def glibc_slist_clean_multi_merge_entail_wit_2_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) (x_4 : Int) (l0_2 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (y_3 = (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (l2 = (x_4 :: l0_2))) (PreH4 : (l3 = (x_3 :: l0))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (ty ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH9 : (cursor ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) (PreH11 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ((( &( "node" ) )) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((( &( "node" ) )) # Ptr |->_)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (x_3 : Int) (l0 : (List Int)) (x_4 : Int) (l0_2 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = (0 : Int))) (PreH4 : (ty ≠ (0 : Int))) (PreH5 : (l2 = (x_4 :: l0_2))) (PreH6 : (l3 = (x_3 :: l0))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (ty ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH11 : (cursor ≠ (0 : Int))) (PreH12 : (x ≠ (0 : Int))) (PreH13 : (x ≠ (0 : Int))) ,
  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
|--
  EX l1_2 : (List Int),
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) ((x_3 :: (@List.nil Int))) (l0) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 y l1_2)
)

noncomputable def glibc_slist_clean_multi_merge_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (y_2 = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l4_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (y_2 = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (y ≠ (0 : Int))) (PreH6 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l4_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_2 l4_2)
)

noncomputable def glibc_slist_clean_multi_merge_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (y = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l4_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_2 l4_2)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (y = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH4 : (cursor ≠ (0 : Int))) (PreH5 : (x ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l4_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x_2 l4_2)
)

noncomputable def glibc_slist_clean_multi_merge_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3)
|--
  EX l4 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l4)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
) ∨
(
forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3)) X) ”
  &&  emp
)

noncomputable def glibc_slist_clean_multi_merge_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
|--
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l3)) X) ”

noncomputable def glibc_slist_clean_multi_merge_return_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (x = (0 : Int))) (PreH3 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X)) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
|--
  TT && emp 

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (y ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_2 : Int,
  “ (l3 = (x_3 :: l0)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (y_2 ≠ (0 : Int))) (PreH2 : (ty ≠ (0 : Int))) (PreH3 : (y_2 ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_3 : Int,
  “ (l3 = (x_3 :: l0)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_2 : Int,
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (z ≠ (0 : Int))) (PreH4 : (y_2 = (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_3 : Int,
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (y_2 ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_3 : Int,
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z ≠ (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (y ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_2 : Int,
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z ≠ (0 : Int))) (PreH2 : (y_2 = (0 : Int))) (PreH3 : (ty ≠ (0 : Int))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y_2 = (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH7 : (cursor ≠ (0 : Int))) (PreH8 : (y ≠ (0 : Int))) (PreH9 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_3 : Int,
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z ≠ (0 : Int))) (PreH2 : (y = (0 : Int))) (PreH3 : (ty ≠ (0 : Int))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y = (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH7 : (cursor ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_2 : Int,
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (y_2 ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (y ≠ (0 : Int))) (PreH7 : (x = (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_3 : Int,
  “ (l3 = (x_3 :: l0)) ” &&
  “ (z = (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) ,
forall (PreH1 : (z = (0 : Int))) (PreH2 : (ty = (0 : Int))) (PreH3 : (y ≠ (0 : Int))) (PreH4 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH5 : (cursor ≠ (0 : Int))) (PreH6 : (x ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) ,
  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX x_3 : Int, EX l0 : (List Int), EX y_2 : Int,
  “ (l3 = (x_3 :: l0)) ” &&
  “ (z = (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l3 = (x_3 :: l0))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : (ty ≠ (0 : Int))) (PreH4 : (y ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) ,
  ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_3 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l3 = (x_3 :: l0)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (l3 = (x_3 :: l0))) (PreH2 : (y_2 ≠ (0 : Int))) (PreH3 : (ty ≠ (0 : Int))) (PreH4 : (y_2 ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (x = (0 : Int))) ,
  ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_4 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l3 = (x_3 :: l0)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l4 = (x_3 :: l0))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (ty = (0 : Int))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y = (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH7 : (cursor ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) ,
  ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_3 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (l4 = (x_3 :: l0))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (ty = (0 : Int))) (PreH4 : (z ≠ (0 : Int))) (PreH5 : (y_2 = (0 : Int))) (PreH6 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH7 : (cursor ≠ (0 : Int))) (PreH8 : (y ≠ (0 : Int))) (PreH9 : (x = (0 : Int))) ,
  ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_4 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (l4 = (x_3 :: l0))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (ty = (0 : Int))) (PreH4 : (y_2 ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (x = (0 : Int))) ,
  ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_4 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l4 = (x_3 :: l0))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (ty = (0 : Int))) (PreH4 : (y ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) ,
  ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_3 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (l4 = (x_3 :: l0))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (y_2 = (0 : Int))) (PreH4 : (ty ≠ (0 : Int))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (y_2 = (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (y ≠ (0 : Int))) (PreH10 : (x = (0 : Int))) ,
  ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_4 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y_2 = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l3)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l4 = (x_3 :: l0))) (PreH2 : (z ≠ (0 : Int))) (PreH3 : (y = (0 : Int))) (PreH4 : (ty ≠ (0 : Int))) (PreH5 : (z ≠ (0 : Int))) (PreH6 : (y = (0 : Int))) (PreH7 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH8 : (cursor ≠ (0 : Int))) (PreH9 : (x ≠ (0 : Int))) (PreH10 : (x ≠ (0 : Int))) ,
  ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_3 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l4 = (x_3 :: l0)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ” &&
  “ (ty ≠ (0 : Int)) ” &&
  “ (z ≠ (0 : Int)) ” &&
  “ (y = (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((z) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((z) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l3)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (l1 : (List Int)) (x : Int) (y : Int) (ty : Int) (l1_2 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y_2 : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_3 : Int) ,
forall (PreH1 : (l3 = (x_3 :: l0))) (PreH2 : (z = (0 : Int))) (PreH3 : (ty = (0 : Int))) (PreH4 : (y_2 ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (y ≠ (0 : Int))) (PreH8 : (x = (0 : Int))) ,
  ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_4 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l3 = (x_3 :: l0)) ” &&
  “ (z = (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y_2 ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x = (0 : Int)) ”
  &&  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_4))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_4 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y_2) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0)
  ** ((&(((y_2) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)

noncomputable def glibc_slist_clean_multi_merge_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (X : ((List Int) -> (Unit -> Prop))) (x : Int) (ty : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (cursor : Int) (x_2 : Int) (y : Int) (z : Int) (x_3 : Int) (l0 : (List Int)) (y_2 : Int) ,
forall (PreH1 : (l3 = (x_3 :: l0))) (PreH2 : (z = (0 : Int))) (PreH3 : (ty = (0 : Int))) (PreH4 : (y ≠ (0 : Int))) (PreH5 : ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X)) (PreH6 : (cursor ≠ (0 : Int))) (PreH7 : (x ≠ (0 : Int))) (PreH8 : (x ≠ (0 : Int))) ,
  ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  cursor l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)
|--
  EX x_4 : Int, EX l0_2 : (List Int), EX y_3 : Int,
  “ (l2 = (x_4 :: l0_2)) ” &&
  “ (l3 = (x_3 :: l0)) ” &&
  “ (z = (0 : Int)) ” &&
  “ (ty = (0 : Int)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.bind ( MonadLib.MonadErr.M  Unit) _ (List Int) (List Int)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X) ” &&
  “ (cursor ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ”
  &&  ((&(((cursor) # struct "list") ->ₛ "next")) # Ptr |-> (y_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_3 l0_2)
  ** ((&(((cursor) # struct "list") ->ₛ "data")) # Int |-> (x_4))
  ** ((&(((y) # struct "list") ->ₛ "next")) # Ptr |-> (y_2))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y_2 l0)
  ** ((&(((y) # struct "list") ->ₛ "data")) # Int |-> (x_3))
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sllseg  x_2 cursor l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l4)

noncomputable def glibc_slist_clean_multi_merge_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (x : Int) (y : Int) (z : Int) ,
  (( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3))
|--
  EX X : ((List Int) -> (Unit -> Prop)),
  EX l1_2 : (List Int),
  EX l2_2 : (List Int),
  EX l3_2 : (List Int),
  (“ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) (glibc_slist_clean_multi_merge_M (l1_2) (l2_2) (l3_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  x l1_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  y l2_2)
  ** ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  z l3_2))
  **
  (ALL retval : Int,
  (EX l4_2 : (List Int),
  “ ((@MonadLib.safeExec Unit (List Int)) (@MonadLib.ATrue Unit) ((@MonadLib.ret ( MonadLib.MonadErr.M  Unit) _ (List Int)) (l4_2)) X) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l4_2))
  -*
  (EX l4 : (List Int),
  “ ((@Permutation Int) l4 ((l1 ++ l2) ++ l3)) ”
  &&  ( SimpleC.EE.QCP_demos_LLM.sll_lib.sll  retval l4)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_glibc_slist_clean_multi_merge_safety_wit_1 : glibc_slist_clean_multi_merge_safety_wit_1 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_2 : glibc_slist_clean_multi_merge_safety_wit_2 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_3 : glibc_slist_clean_multi_merge_safety_wit_3 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_4 : glibc_slist_clean_multi_merge_safety_wit_4 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_5 : glibc_slist_clean_multi_merge_safety_wit_5 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_6 : glibc_slist_clean_multi_merge_safety_wit_6 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_7 : glibc_slist_clean_multi_merge_safety_wit_7 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_8 : glibc_slist_clean_multi_merge_safety_wit_8 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_9 : glibc_slist_clean_multi_merge_safety_wit_9 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_10 : glibc_slist_clean_multi_merge_safety_wit_10 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_11 : glibc_slist_clean_multi_merge_safety_wit_11 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_12 : glibc_slist_clean_multi_merge_safety_wit_12 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_13 : glibc_slist_clean_multi_merge_safety_wit_13 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_14 : glibc_slist_clean_multi_merge_safety_wit_14 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_15 : glibc_slist_clean_multi_merge_safety_wit_15 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_16 : glibc_slist_clean_multi_merge_safety_wit_16 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_17 : glibc_slist_clean_multi_merge_safety_wit_17 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_18 : glibc_slist_clean_multi_merge_safety_wit_18 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_19 : glibc_slist_clean_multi_merge_safety_wit_19 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_20 : glibc_slist_clean_multi_merge_safety_wit_20 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_21 : glibc_slist_clean_multi_merge_safety_wit_21 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_22 : glibc_slist_clean_multi_merge_safety_wit_22 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_23 : glibc_slist_clean_multi_merge_safety_wit_23 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_24 : glibc_slist_clean_multi_merge_safety_wit_24 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_25 : glibc_slist_clean_multi_merge_safety_wit_25 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_26 : glibc_slist_clean_multi_merge_safety_wit_26 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_27 : glibc_slist_clean_multi_merge_safety_wit_27 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_28 : glibc_slist_clean_multi_merge_safety_wit_28 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_29 : glibc_slist_clean_multi_merge_safety_wit_29 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_30 : glibc_slist_clean_multi_merge_safety_wit_30 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_31 : glibc_slist_clean_multi_merge_safety_wit_31 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_32 : glibc_slist_clean_multi_merge_safety_wit_32 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_33 : glibc_slist_clean_multi_merge_safety_wit_33 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_34 : glibc_slist_clean_multi_merge_safety_wit_34 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_35 : glibc_slist_clean_multi_merge_safety_wit_35 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_36 : glibc_slist_clean_multi_merge_safety_wit_36 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_37 : glibc_slist_clean_multi_merge_safety_wit_37 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_38 : glibc_slist_clean_multi_merge_safety_wit_38 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_39 : glibc_slist_clean_multi_merge_safety_wit_39 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_40 : glibc_slist_clean_multi_merge_safety_wit_40 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_41 : glibc_slist_clean_multi_merge_safety_wit_41 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_42 : glibc_slist_clean_multi_merge_safety_wit_42 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_43 : glibc_slist_clean_multi_merge_safety_wit_43 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_44 : glibc_slist_clean_multi_merge_safety_wit_44 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_45 : glibc_slist_clean_multi_merge_safety_wit_45 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_46 : glibc_slist_clean_multi_merge_safety_wit_46 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_47 : glibc_slist_clean_multi_merge_safety_wit_47 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_48 : glibc_slist_clean_multi_merge_safety_wit_48 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_49 : glibc_slist_clean_multi_merge_safety_wit_49 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_safety_wit_50 : glibc_slist_clean_multi_merge_safety_wit_50 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_1 : glibc_slist_clean_multi_merge_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_2 : glibc_slist_clean_multi_merge_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_3 : glibc_slist_clean_multi_merge_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_4 : glibc_slist_clean_multi_merge_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_5 : glibc_slist_clean_multi_merge_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_6 : glibc_slist_clean_multi_merge_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_7 : glibc_slist_clean_multi_merge_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_8 : glibc_slist_clean_multi_merge_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_9 : glibc_slist_clean_multi_merge_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_10 : glibc_slist_clean_multi_merge_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_11 : glibc_slist_clean_multi_merge_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_12 : glibc_slist_clean_multi_merge_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_13 : glibc_slist_clean_multi_merge_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_14 : glibc_slist_clean_multi_merge_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_15 : glibc_slist_clean_multi_merge_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_16 : glibc_slist_clean_multi_merge_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_17 : glibc_slist_clean_multi_merge_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_18 : glibc_slist_clean_multi_merge_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_19 : glibc_slist_clean_multi_merge_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_20 : glibc_slist_clean_multi_merge_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_1_1 : glibc_slist_clean_multi_merge_entail_wit_1_1 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_1_2 : glibc_slist_clean_multi_merge_entail_wit_1_2 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_1 : glibc_slist_clean_multi_merge_entail_wit_2_1 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_2 : glibc_slist_clean_multi_merge_entail_wit_2_2 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_3 : glibc_slist_clean_multi_merge_entail_wit_2_3 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_4 : glibc_slist_clean_multi_merge_entail_wit_2_4 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_5 : glibc_slist_clean_multi_merge_entail_wit_2_5 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_6 : glibc_slist_clean_multi_merge_entail_wit_2_6 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_7 : glibc_slist_clean_multi_merge_entail_wit_2_7 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_8 : glibc_slist_clean_multi_merge_entail_wit_2_8 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_9 : glibc_slist_clean_multi_merge_entail_wit_2_9 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_10 : glibc_slist_clean_multi_merge_entail_wit_2_10 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_11 : glibc_slist_clean_multi_merge_entail_wit_2_11 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_12 : glibc_slist_clean_multi_merge_entail_wit_2_12 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_13 : glibc_slist_clean_multi_merge_entail_wit_2_13 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_14 : glibc_slist_clean_multi_merge_entail_wit_2_14 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_15 : glibc_slist_clean_multi_merge_entail_wit_2_15 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_16 : glibc_slist_clean_multi_merge_entail_wit_2_16 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_17 : glibc_slist_clean_multi_merge_entail_wit_2_17 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_18 : glibc_slist_clean_multi_merge_entail_wit_2_18 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_19 : glibc_slist_clean_multi_merge_entail_wit_2_19 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_entail_wit_2_20 : glibc_slist_clean_multi_merge_entail_wit_2_20 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_return_wit_1 : glibc_slist_clean_multi_merge_return_wit_1 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_return_wit_2 : glibc_slist_clean_multi_merge_return_wit_2 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_return_wit_3 : glibc_slist_clean_multi_merge_return_wit_3 (programVariables := programVariables)
  proof_of_glibc_slist_clean_multi_merge_low_level_spec_entail_high_level_spec : glibc_slist_clean_multi_merge_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_multi_merge_rel_goal
