import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.bst_fp_c_program
import SimpleC.EE.QCP_demos_LLM.generated.bst_fp_def_h_program
import SimpleC.EE.QCP_demos_LLM.bst_fp_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.bst_fp_strategy_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.bst_fp_c_program
open SimpleC.EE.QCP_demos_LLM.generated.bst_fp_def_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.bst_fp_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance bst_fp_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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


noncomputable def bst_fp_strategy0 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (tr0 : tree) (fa : Int),
    TT &&
    emp **
    ((store_tree p fa tr0))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL tr1 : tree, 
(
      TT &&
      (“ (tr0 = tr1) ”) &&
      emp) -* (
      TT &&
      emp **
      ((store_tree p fa tr1)))
      )

noncomputable def bst_fp_strategy1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL pt : partial_tree, ALL q : Int, ALL r : Int, ALL p : Int, 
(
    TT &&
    (“ (pt = (empty_partial_tree)) ”) &&
    emp **
    ((p # PTR |-> (r)))) -* (
    TT &&
    emp **
    ((store_ptb p p q q pt)) **
    ((p # PTR |-> (r))))
    )

noncomputable def bst_fp_strategy2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (fa : Int) (p : Int),
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "father"))) # PTR |-> (fa)))
    |--
    (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "father"))) # PTR |-> (fa)))
    ) ** (
    ALL tr0 : tree, ALL tr1 : tree, ALL v : Int, ALL tr2 : tree, ALL k : Int, ALL l : Int, ALL r : Int, 
(
      TT &&
      (“ (Not (p = (0 : Int))) ”) &&
      (“ ((-(2147483648 : Int)) <= k) ”) &&
      (“ (k <= (2147483647 : Int)) ”) &&
      (“ (tr0 = (make_tree tr1 k v tr2)) ”) &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "key"))) # INT |-> (k))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "value"))) # INT |-> (v))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "father"))) # PTR |-> (fa))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "left"))) # PTR |-> (l))) **
      ((store_tree l p tr1)) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "right"))) # PTR |-> (r))) **
      ((store_tree r p tr2))) -* (
      TT &&
      emp **
      ((store_tree p fa tr0)))
      )

structure bst_fp_Strategy_Correct [programVariables : CEnv] : Type where
  bst_fp_strategy0_correctness : bst_fp_strategy0 (programVariables := programVariables)
  bst_fp_strategy1_correctness : bst_fp_strategy1 (programVariables := programVariables)
  bst_fp_strategy2_correctness : bst_fp_strategy2 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.bst_fp_strategy_goal
