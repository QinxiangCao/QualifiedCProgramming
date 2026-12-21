import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.avl_c_program
import SimpleC.EE.QCP_demos_LLM.generated.avl_def_h_program
import SimpleC.EE.QCP_demos_LLM.avl_shape

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.avl_c_program
open SimpleC.EE.QCP_demos_LLM.generated.avl_def_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance avl_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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


noncomputable def avl_strategy0 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (tr0 : tree),
    TT &&
    emp **
    ((store_tree p tr0))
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
      ((store_tree p tr1)))
      )

noncomputable def avl_strategy9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int),
    TT &&
    emp **
    ((store_tree_shape p))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((store_tree_shape p)))
    )

noncomputable def avl_strategy12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int),
    TT &&
    emp **
    ((store_non_empty_tree p))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((store_non_empty_tree p)))
    )

noncomputable def avl_strategy25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # UCHAR |-> (x)))
    |--
    (
    TT &&
    (“ (x >= (0 : Int)) ”) &&
    emp **
    ((p # UCHAR |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def avl_strategy26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (x : Int) (p : Int),
    TT &&
    emp **
    ((p # UCHAR |-> (x)))
    |--
    (
    TT &&
    (“ (x <= (255 : Int)) ”) &&
    emp **
    ((p # UCHAR |-> (x)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def avl_strategy7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (l : Int) (v : Int) (k : Int) (h : Int) (r : Int) (p : Int),
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "key"))) # INT |-> (k))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "value"))) # INT |-> (v))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "height"))) # UCHAR |-> (h))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "lchild"))) # PTR |-> (l))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "rchild"))) # PTR |-> (r)))
    |--
    (
    TT &&
    emp **
    ((single_tree_node p k v h l r))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def avl_strategy8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL p : Int, ALL v : Int, ALL l : Int, ALL r : Int, ALL h : Int, ALL k : Int, 
(
    TT &&
    emp **
    ((single_tree_node p k v h l r))) -* (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "key"))) # INT |-> (k))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "value"))) # INT |-> (v))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "height"))) # UCHAR |-> (h))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "lchild"))) # PTR |-> (l))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "rchild"))) # PTR |-> (r))))
    )

noncomputable def avl_strategy1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (tr : tree),
    TT &&
    (“ (Not (p = (0 : Int))) ”) &&
    emp **
    ((store_tree p tr))
    |--
    EX k : Int, EX v : Int, EX h : Int, EX l : Int, EX r : Int, EX tr1 : tree, EX tr2 : tree, 
      (
      TT &&
      (“ (Not (p = (0 : Int))) ”) &&
      (“ (tr = (make_tree tr1 tr2)) ”) &&
      emp **
      ((single_tree_node p k v h l r)) **
      ((store_tree l tr1)) **
      ((store_tree r tr2))
      ) ** (
(
      TT &&
      emp) -* (
      TT &&
      emp)
      )

noncomputable def avl_strategy2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int),
    TT &&
    (“ (Not (p = (0 : Int))) ”) &&
    emp
    |--
    (
    TT &&
    (“ (Not (p = (0 : Int))) ”) &&
    emp
    ) ** (
    ALL tr : tree, ALL tr1 : tree, ALL tr2 : tree, ALL l : Int, ALL v : Int, ALL h : Int, ALL k : Int, ALL r : Int, 
(
      TT &&
      (“ (tr = (make_tree tr1 tr2)) ”) &&
      emp **
      ((single_tree_node p k v h l r)) **
      ((store_tree l tr1)) **
      ((store_tree r tr2))) -* (
      TT &&
      emp **
      ((store_tree p tr)))
      )

noncomputable def avl_strategy3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (tr : tree),
    TT &&
    (“ (p = (0 : Int)) ”) &&
    emp **
    ((store_tree p tr))
    |--
    (
    TT &&
    (“ (p = (0 : Int)) ”) &&
    (“ (tr = (empty)) ”) &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def avl_strategy4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int),
    TT &&
    (“ (p = (0 : Int)) ”) &&
    emp
    |--
    (
    TT &&
    (“ (p = (0 : Int)) ”) &&
    emp
    ) ** (
    ALL tr : tree, 
(
      TT &&
      (“ (tr = (empty)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((store_tree p tr)))
      )

noncomputable def avl_strategy10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int),
    TT &&
    emp **
    ((store_tree_shape p))
    |--
    EX tr : tree, 
      (
      TT &&
      emp **
      ((store_tree p tr))
      ) ** (
(
      TT &&
      emp) -* (
      TT &&
      emp)
      )

noncomputable def avl_strategy11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL p : Int, ALL tr : tree, 
(
    TT &&
    emp **
    ((store_tree p tr))) -* (
    TT &&
    emp **
    ((store_tree_shape p)))
    )

noncomputable def avl_strategy13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int),
    TT &&
    emp **
    ((store_non_empty_tree p))
    |--
    (
    TT &&
    (“ (Not (p = (0 : Int))) ”) &&
    emp **
    ((store_tree_shape p))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def avl_strategy15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int),
    TT &&
    (“ (Not (p = (0 : Int))) ”) &&
    emp
    |--
    (
    TT &&
    (“ (Not (p = (0 : Int))) ”) &&
    emp
    ) ** (
(
    TT &&
    emp **
    ((store_tree_shape p))) -* (
    TT &&
    emp **
    ((store_non_empty_tree p)))
    )

noncomputable def avl_strategy16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int),
    TT &&
    (“ (Not (p = (0 : Int))) ”) &&
    emp
    |--
    (
    TT &&
    (“ (Not (p = (0 : Int))) ”) &&
    emp
    ) ** (
    ALL tr : tree, ALL tr1 : tree, ALL tr2 : tree, ALL l : Int, ALL v : Int, ALL h : Int, ALL k : Int, ALL r : Int, 
(
      TT &&
      (“ (tr = (make_tree tr1 tr2)) ”) &&
      emp **
      ((single_tree_node p k v h l r)) **
      ((store_tree l tr1)) **
      ((store_tree r tr2))) -* (
      TT &&
      emp **
      ((store_tree p tr)))
      )

noncomputable def avl_strategy17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL tr : tree, 
(
    TT &&
    (“ (tr = (empty)) ”) &&
    emp) -* (
    TT &&
    emp **
    ((store_tree (0 : Int) tr)))
    )

noncomputable def avl_strategy5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (v : Int) (l : Int) (r : Int) (h : Int) (k : Int),
    TT &&
    emp **
    ((single_tree_node p k v h l r))
    |--
    (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "key"))) # INT |-> (k))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "value"))) # INT |-> (v))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "height"))) # UCHAR |-> (h))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "lchild"))) # PTR |-> (l))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "rchild"))) # PTR |-> (r)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def avl_strategy6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.avl_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL l : Int, ALL v : Int, ALL k : Int, ALL h : Int, ALL r : Int, ALL p : Int, 
(
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "key"))) # INT |-> (k))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "value"))) # INT |-> (v))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "height"))) # UCHAR |-> (h))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "lchild"))) # PTR |-> (l))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "tree")) "rchild"))) # PTR |-> (r)))) -* (
    TT &&
    emp **
    ((single_tree_node p k v h l r)))
    )

structure avl_Strategy_Correct [programVariables : CEnv] : Type where
  avl_strategy0_correctness : avl_strategy0 (programVariables := programVariables)
  avl_strategy9_correctness : avl_strategy9 (programVariables := programVariables)
  avl_strategy12_correctness : avl_strategy12 (programVariables := programVariables)
  avl_strategy25_correctness : avl_strategy25 (programVariables := programVariables)
  avl_strategy26_correctness : avl_strategy26 (programVariables := programVariables)
  avl_strategy7_correctness : avl_strategy7 (programVariables := programVariables)
  avl_strategy8_correctness : avl_strategy8 (programVariables := programVariables)
  avl_strategy1_correctness : avl_strategy1 (programVariables := programVariables)
  avl_strategy2_correctness : avl_strategy2 (programVariables := programVariables)
  avl_strategy3_correctness : avl_strategy3 (programVariables := programVariables)
  avl_strategy4_correctness : avl_strategy4 (programVariables := programVariables)
  avl_strategy10_correctness : avl_strategy10 (programVariables := programVariables)
  avl_strategy11_correctness : avl_strategy11 (programVariables := programVariables)
  avl_strategy13_correctness : avl_strategy13 (programVariables := programVariables)
  avl_strategy15_correctness : avl_strategy15 (programVariables := programVariables)
  avl_strategy16_correctness : avl_strategy16 (programVariables := programVariables)
  avl_strategy17_correctness : avl_strategy17 (programVariables := programVariables)
  avl_strategy5_correctness : avl_strategy5 (programVariables := programVariables)
  avl_strategy6_correctness : avl_strategy6 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_goal
