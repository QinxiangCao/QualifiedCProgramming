import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program
import SimpleC.EE.QCP_demos_LLM.generated.dll_shape_def_h_program
import SimpleC.EE.QCP_demos_LLM.dll_shape_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.dll_shape_strategy_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program
open SimpleC.EE.QCP_demos_LLM.generated.dll_shape_def_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance dll_shape_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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


noncomputable def dll_shape_strategy1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (x : Int),
    TT &&
    emp **
    ((dlistrep_shape (0 : Int) x))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def dll_shape_strategy2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL x : Int, 
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((dlistrep_shape (0 : Int) x)))
    )

noncomputable def dll_shape_strategy3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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
    ALL x : Int, 
(
      TT &&
      emp) -* (
      TT &&
      emp **
      ((dlistrep_shape p x)))
      )

noncomputable def dll_shape_strategy4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (x : Int),
    TT &&
    (“ (p = (0 : Int)) ” || “ ((0 : Int) = p) ”) &&
    emp **
    ((dlistrep_shape p x))
    |--
    (
    TT &&
    (“ (p = (0 : Int)) ” || “ ((0 : Int) = p) ”) &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def dll_shape_strategy12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL x : Int, ALL q : Int, ALL r : Int, ALL p : Int, 
(
    TT &&
    (“ (q = r) ”) &&
    (“ (x = q) ”) &&
    emp **
    ((dlistrep_shape p x))) -* (
    TT &&
    emp **
    ((dllseg_shape p q r p)) **
    ((dlistrep_shape p x)))
    )

noncomputable def dll_shape_strategy7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (q : Int) (x : Int) (p : Int) (r : Int) (s : Int),
    TT &&
    (“ (q = x) ”) &&
    emp **
    ((dllseg_shape p q r s))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp **
    ((dlistrep_shape s r))) -* (
    TT &&
    emp **
    ((dlistrep_shape p x)))
    )

noncomputable def dll_shape_strategy13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (s : Int) (n : Int) (m : Int),
    TT &&
    (“ (m = n) ”) &&
    (“ (Not (s = (0 : Int))) ”) &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "next"))) # PTR |-> (n)))
    |--
    (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "next"))) # PTR |-> (n)))
    ) ** (
    ALL x : Int, ALL p : Int, ALL y : Int, ALL q : Int, 
(
      TT &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "data"))) # INT |-> (x))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "next"))) # PTR |-> (m))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "prev"))) # PTR |-> (y))) **
      ((dllseg_shape p q y s))) -* (
      TT &&
      emp **
      ((dllseg_shape p q s m)))
      )

noncomputable def dll_shape_strategy14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (m : Int) (p : Int) (s : Int) (q : Int),
    TT &&
    (“ (Not (m = p)) ”) &&
    emp **
    ((dllseg_shape p q s m))
    |--
    EX x : Int, EX y : Int, 
      (
      TT &&
      (“ (Not (s = (0 : Int))) ”) &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "data"))) # INT |-> (x))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "next"))) # PTR |-> (m))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "prev"))) # PTR |-> (y))) **
      ((dllseg_shape p q y s))
      ) ** (
      ALL n : Int, 
(
        TT &&
        emp **
        (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "prev"))) # PTR |-> (n)))) -* (
        TT &&
        emp **
        (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "prev"))) # PTR |-> (n))))
        )

noncomputable def dll_shape_strategy15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (q : Int) (x : Int) (t : Int) (p : Int) (r : Int) (s : Int),
    TT &&
    (“ (p = t) ”) &&
    (“ (q = x) ”) &&
    emp **
    ((dllseg_shape p q r s))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp **
    ((dlistrep_shape s r))) -* (
    TT &&
    emp **
    ((dlistrep_shape t x)))
    )

noncomputable def dll_shape_strategy16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (s : Int) (q : Int) (p : Int) (m : Int),
    TT &&
    (“ (Not (s = q)) ”) &&
    emp **
    ((dllseg_shape p q s m))
    |--
    EX x : Int, EX y : Int, 
      (
      TT &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "data"))) # INT |-> (x))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "next"))) # PTR |-> (m))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "prev"))) # PTR |-> (y))) **
      ((dllseg_shape p q y s))
      ) ** (
      ALL n : Int, 
(
        TT &&
        emp **
        (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "next"))) # PTR |-> (n)))) -* (
        TT &&
        emp **
        (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const s (FET_struct "list")) "next"))) # PTR |-> (n))))
        )

noncomputable def dll_shape_strategy8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (x : Int),
    TT &&
    emp **
    ((dlistrep_shape p x))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL y : Int, 
(
      TT &&
      (“ (x = y) ”) &&
      emp) -* (
      TT &&
      emp **
      ((dlistrep_shape p y)))
      )

noncomputable def dll_shape_strategy11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (s : Int) (r : Int) (q : Int),
    TT &&
    (“ (q = r) ”) &&
    (“ (p = s) ”) &&
    emp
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
    ((dllseg_shape p q r s)))
    )

noncomputable def dll_shape_strategy5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (prev : Int),
    TT &&
    (“ (Not (p = (0 : Int))) ” || “ (Not ((0 : Int) = p)) ”) &&
    emp **
    ((dlistrep_shape p prev))
    |--
    EX x : Int, EX y : Int, 
      (
      TT &&
      (“ (Not (p = (0 : Int))) ” || “ (Not ((0 : Int) = p)) ”) &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "data"))) # INT |-> (x))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "next"))) # PTR |-> (y))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "prev"))) # PTR |-> (prev))) **
      ((dlistrep_shape y p))
      ) ** (
      ALL q : Int, 
(
        TT &&
        emp **
        (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "data"))) # INT |-> (q)) || ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "next"))) # PTR |-> (q)) || ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "prev"))) # PTR |-> (q)))) -* (
        TT &&
        emp **
        (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "data"))) # INT |-> (q)) || ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "next"))) # PTR |-> (q)) || ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "prev"))) # PTR |-> (q))))
        )

noncomputable def dll_shape_strategy6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.dll_shape_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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
    ALL prev : Int, ALL x : Int, ALL y : Int, 
(
      TT &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "data"))) # INT |-> (x))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "next"))) # PTR |-> (y))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "list")) "prev"))) # PTR |-> (prev))) **
      ((dlistrep_shape y p))) -* (
      TT &&
      emp **
      ((dlistrep_shape p prev)))
      )

structure dll_shape_Strategy_Correct [programVariables : CEnv] : Type where
  dll_shape_strategy1_correctness : dll_shape_strategy1 (programVariables := programVariables)
  dll_shape_strategy2_correctness : dll_shape_strategy2 (programVariables := programVariables)
  dll_shape_strategy3_correctness : dll_shape_strategy3 (programVariables := programVariables)
  dll_shape_strategy4_correctness : dll_shape_strategy4 (programVariables := programVariables)
  dll_shape_strategy12_correctness : dll_shape_strategy12 (programVariables := programVariables)
  dll_shape_strategy7_correctness : dll_shape_strategy7 (programVariables := programVariables)
  dll_shape_strategy13_correctness : dll_shape_strategy13 (programVariables := programVariables)
  dll_shape_strategy14_correctness : dll_shape_strategy14 (programVariables := programVariables)
  dll_shape_strategy15_correctness : dll_shape_strategy15 (programVariables := programVariables)
  dll_shape_strategy16_correctness : dll_shape_strategy16 (programVariables := programVariables)
  dll_shape_strategy8_correctness : dll_shape_strategy8 (programVariables := programVariables)
  dll_shape_strategy11_correctness : dll_shape_strategy11 (programVariables := programVariables)
  dll_shape_strategy5_correctness : dll_shape_strategy5 (programVariables := programVariables)
  dll_shape_strategy6_correctness : dll_shape_strategy6 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.dll_shape_strategy_goal
