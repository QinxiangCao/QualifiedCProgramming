import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.sll_c_program
import SimpleC.EE.QCP_demos_LLM.generated.sll_def_h_program
import SimpleC.EE.QCP_demos_LLM.sll_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.sll_c_program
open SimpleC.EE.QCP_demos_LLM.generated.sll_def_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance sll_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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


noncomputable def sll_strategy3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int),
    TT &&
    emp **
    ((sll p (@List.nil Int)))
    |--
    (
    TT &&
    (“ (p = (0 : Int)) ”) &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def sll_strategy4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL p : Int, 
(
    TT &&
    (“ (p = (0 : Int)) ”) &&
    emp) -* (
    TT &&
    emp **
    ((sll p (@List.nil Int))))
    )

noncomputable def sll_strategy5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL l : (List Int), 
(
    TT &&
    (“ (l = (@List.nil Int)) ”) &&
    emp) -* (
    TT &&
    emp **
    ((sll (0 : Int) l)))
    )

noncomputable def sll_strategy6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (x0 : Int) (l0 : (List Int)),
    TT &&
    emp **
    ((sll p (@List.cons Int x0 l0)))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l1 : (List Int), ALL x1 : Int, 
(
      TT &&
      (“ (x0 = x1) ”) &&
      (“ (l0 = l1) ”) &&
      emp) -* (
      TT &&
      emp **
      ((sll p (@List.cons Int x1 l1))))
      )

noncomputable def sll_strategy21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (l : (List Int)),
    TT &&
    (“ (Not (p = (0 : Int))) ” || “ (Not ((0 : Int) = p)) ”) &&
    emp **
    ((sll p l))
    |--
    EX d : Int, EX q : Int, EX l0 : (List Int), 
      (
      TT &&
      (“ (Not (p = (0 : Int))) ” || “ (Not ((0 : Int) = p)) ”) &&
      (“ (l = (@List.cons Int d l0)) ”) &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "data"))) # INT |-> (d))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "next"))) # PTR |-> (q))) **
      ((sll q l0))
      ) ** (
(
      TT &&
      emp) -* (
      TT &&
      emp)
      )

noncomputable def sll_strategy22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (l0 : (List Int)) (d : Int) (q : Int),
    TT &&
    (“ (Not (p = (0 : Int))) ” || “ (Not ((0 : Int) = p)) ”) &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "data"))) # INT |-> (d))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "next"))) # PTR |-> (q))) **
    ((sll q l0))
    |--
    EX l : (List Int), 
      (
      TT &&
      (“ (Not (p = (0 : Int))) ” || “ (Not ((0 : Int) = p)) ”) &&
      (“ (l = (@List.cons Int d l0)) ”) &&
      emp **
      ((sll p l))
      ) ** (
(
      TT &&
      emp) -* (
      TT &&
      emp)
      )

noncomputable def sll_strategy14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL l : (List Int), ALL p : Int, ALL l0 : (List Int), 
(
    TT &&
    (“ (l = (@List.nil Int)) ”) &&
    emp **
    ((sll p l0))) -* (
    TT &&
    emp **
    ((sllseg p p l)) **
    ((sll p l0)))
    )

noncomputable def sll_strategy15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL l : (List Int), ALL h : Int, ALL p : Int, 
(
    TT &&
    (“ (l = (@List.nil Int)) ”) &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "data"))) # INT |-> (h)))) -* (
    TT &&
    emp **
    ((sllseg p p l)) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "data"))) # INT |-> (h))))
    )

noncomputable def sll_strategy16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL l : (List Int), ALL q : Int, ALL p : Int, 
(
    TT &&
    (“ (l = (@List.nil Int)) ”) &&
    emp **
    ((p # PTR |-> (q)))) -* (
    TT &&
    emp **
    ((sllbseg p p l)) **
    ((p # PTR |-> (q))))
    )

noncomputable def sll_strategy17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL ty : front_end_type, ALL l : (List Int), ALL p : Int, 
(
    TT &&
    (“ (l = (@List.nil Int)) ”) &&
    emp **
    ((p # ty |->_))) -* (
    TT &&
    emp **
    ((sllbseg p p l)) **
    ((p # ty |->_)))
    )

noncomputable def sll_strategy18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (l1 : (List Int)) (p : Int) (v1 : Int) (q : Int),
    TT &&
    emp **
    ((sllbseg p q l1)) **
    ((q # PTR |-> (v1)))
    |--
    (
    TT &&
    emp **
    ((q # PTR |-> (v1)))
    ) ** (
    ALL l2 : (List Int), ALL v2 : Int, 
(
      TT &&
      (“ (l1 = l2) ”) &&
      emp **
      ((q # PTR |-> (v2)))) -* (
      TT &&
      emp **
      ((sllbseg p q l2)) **
      ((q # PTR |-> (v2))))
      )

noncomputable def sll_strategy19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (ty : front_end_type) (l1 : (List Int)) (p : Int) (q : Int),
    TT &&
    emp **
    ((sllbseg p q l1)) **
    ((q # ty |->_))
    |--
    (
    TT &&
    emp **
    ((q # ty |->_))
    ) ** (
    ALL l2 : (List Int), ALL r : Int, 
(
      TT &&
      (“ (q = r) ”) &&
      (“ (l1 = l2) ”) &&
      emp **
      ((r # ty |->_))) -* (
      TT &&
      emp **
      ((sllbseg p r l2)) **
      ((r # ty |->_)))
      )

noncomputable def sll_strategy20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int),
    TT &&
    (“ (p = (0 : Int)) ” || “ ((0 : Int) = p) ”) &&
    emp
    |--
    (
    TT &&
    (“ (p = (0 : Int)) ” || “ ((0 : Int) = p) ”) &&
    emp
    ) ** (
    ALL l : (List Int), 
(
      TT &&
      (“ (l = (@List.nil Int)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((sll p l)))
      )

noncomputable def sll_strategy7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (l0 : (List Int)),
    TT &&
    emp **
    ((sll p l0))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l1 : (List Int), 
(
      TT &&
      (“ (l0 = l1) ”) &&
      emp) -* (
      TT &&
      emp **
      ((sll p l1)))
      )

noncomputable def sll_strategy10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (x : Int) (l : (List Int)),
    TT &&
    emp **
    ((sll p (@List.cons Int x l)))
    |--
    EX y : Int, 
      (
      TT &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "data"))) # INT |-> (x))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "next"))) # PTR |-> (y))) **
      ((sll y l))
      ) ** (
(
      TT &&
      emp) -* (
      TT &&
      emp)
      )

noncomputable def sll_strategy11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL p : Int, ALL x : Int, ALL y : Int, ALL l : (List Int), 
(
    TT &&
    (“ (Not (p = (0 : Int))) ”) &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "data"))) # INT |-> (x))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "next"))) # PTR |-> (y))) **
    ((sll y l))) -* (
    TT &&
    emp **
    ((sll p (@List.cons Int x l))))
    )

noncomputable def sll_strategy8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (l : (List Int)),
    TT &&
    (“ (Not (p = (0 : Int))) ” || “ (Not ((0 : Int) = p)) ”) &&
    emp **
    ((sll p l))
    |--
    EX x : Int, EX l0 : (List Int), 
      (
      TT &&
      (“ (Not (p = (0 : Int))) ” || “ (Not ((0 : Int) = p)) ”) &&
      (“ (l = (@List.cons Int x l0)) ”) &&
      emp **
      ((sll p (@List.cons Int x l0)))
      ) ** (
      ALL q : Int, 
(
        TT &&
        emp **
        (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "data"))) # INT |-> (q)) || ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "next"))) # PTR |-> (q)))) -* (
        TT &&
        emp **
        (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "data"))) # INT |-> (q)) || ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "next"))) # PTR |-> (q))))
        )

noncomputable def sll_strategy9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int),
    TT &&
    (“ (Not (p = (0 : Int))) ” || “ (Not ((0 : Int) = p)) ”) &&
    emp
    |--
    (
    TT &&
    (“ (Not (p = (0 : Int))) ” || “ (Not ((0 : Int) = p)) ”) &&
    emp
    ) ** (
    ALL l : (List Int), ALL x : Int, ALL l0 : (List Int), 
(
      TT &&
      (“ (l = (@List.cons Int x l0)) ”) &&
      emp **
      ((sll p (@List.cons Int x l0)))) -* (
      TT &&
      emp **
      ((sll p l)))
      )

structure sll_Strategy_Correct [programVariables : CEnv] : Type where
  sll_strategy3_correctness : sll_strategy3 (programVariables := programVariables)
  sll_strategy4_correctness : sll_strategy4 (programVariables := programVariables)
  sll_strategy5_correctness : sll_strategy5 (programVariables := programVariables)
  sll_strategy6_correctness : sll_strategy6 (programVariables := programVariables)
  sll_strategy21_correctness : sll_strategy21 (programVariables := programVariables)
  sll_strategy22_correctness : sll_strategy22 (programVariables := programVariables)
  sll_strategy14_correctness : sll_strategy14 (programVariables := programVariables)
  sll_strategy15_correctness : sll_strategy15 (programVariables := programVariables)
  sll_strategy16_correctness : sll_strategy16 (programVariables := programVariables)
  sll_strategy17_correctness : sll_strategy17 (programVariables := programVariables)
  sll_strategy18_correctness : sll_strategy18 (programVariables := programVariables)
  sll_strategy19_correctness : sll_strategy19 (programVariables := programVariables)
  sll_strategy20_correctness : sll_strategy20 (programVariables := programVariables)
  sll_strategy7_correctness : sll_strategy7 (programVariables := programVariables)
  sll_strategy10_correctness : sll_strategy10 (programVariables := programVariables)
  sll_strategy11_correctness : sll_strategy11 (programVariables := programVariables)
  sll_strategy8_correctness : sll_strategy8 (programVariables := programVariables)
  sll_strategy9_correctness : sll_strategy9 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_goal
