import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program
import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_def_h_program
import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program
open SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_def_h_program
open SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance pointf_array_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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


noncomputable def pointf_array_strategy20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (i : Int) (p : Int) (a : PointF),
    TT &&
    emp **
    ((store_pointf (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) a))
    |--
    (
    TT &&
    emp **
    ((store_pointf (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) a))
    ) ** (
    ALL vx : fp32, ALL vy : fp32, 
(
      TT &&
      emp **
      ((store_pointf (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (pointf_mk vx vy)))) -* (
      TT &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "x"))) # Float |-> (vx))) **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "y"))) # Float |-> (vy))))
      )

noncomputable def pointf_array_strategy25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (i : Int) (n : Int) (__default_PointF : PointF) (p : Int) (l : (List PointF)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((store_pointf (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (pointf_mk (pointf_get_x (Znth i l __default_PointF)) (pointf_get_y (Znth i l __default_PointF))))) **
    ((PointFArray.missing_i p i (0 : Int) n l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.full p n l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (i : Int) (y : Int) (x : Int) (__default_PointF : PointF) (p : Int) (l : (List PointF)),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((store_pointf (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (pointf_mk (pointf_get_x (Znth (i - x) l __default_PointF)) (pointf_get_y (Znth (i - x) l __default_PointF))))) **
    ((PointFArray.missing_i p i x y l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.seg p x y l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (vx : fp32) (vy : fp32) (p : Int),
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "PointF")) "x"))) # Float |-> (vx))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "PointF")) "y"))) # Float |-> (vy)))
    |--
    (
    TT &&
    emp **
    ((store_pointf p (pointf_mk vx vy)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (vy : fp32) (vx : fp32) (p : Int),
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "PointF")) "y"))) # Float |-> (vy))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "PointF")) "x"))) # Float |-> (vx)))
    |--
    (
    TT &&
    emp **
    ((store_pointf p (pointf_mk vx vy)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (vx : fp32) (vy : fp32) (p : Int) (i : Int),
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "x"))) # Float |-> (vx))) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "y"))) # Float |-> (vy)))
    |--
    (
    TT &&
    emp **
    ((store_pointf (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (pointf_mk vx vy)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (i : Int) (n : Int) (p : Int) (l : (List PointF)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((PointFArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.missing_i p i (0 : Int) n l))
    ) ** (
    ALL v : PointF, ALL __default_PointF : PointF, 
(
      TT &&
      (“ (v = (Znth i l __default_PointF)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((store_pointf (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) v)))
      )

noncomputable def pointf_array_strategy4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (l1 : (List PointF)) (n : Int),
    TT &&
    emp **
    ((PointFArray.full p n l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l2 : (List PointF), 
(
      TT &&
      (“ (l1 = l2) ”) &&
      emp) -* (
      TT &&
      emp **
      ((PointFArray.full p n l2)))
      )

noncomputable def pointf_array_strategy5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (v : Int) (l : (List PointF)) (n : Int) (i : Int),
    TT &&
    emp **
    ((PointFArray.missing_i p i v n l))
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
    ((PointFArray.missing_i p i v n l)))
    )

noncomputable def pointf_array_strategy6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (y : Int) (l1 : (List PointF)) (x : Int),
    TT &&
    emp **
    ((PointFArray.seg p x y l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l2 : (List PointF), 
(
      TT &&
      (“ (l1 = l2) ”) &&
      emp) -* (
      TT &&
      emp **
      ((PointFArray.seg p x y l2)))
      )

noncomputable def pointf_array_strategy7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (i : Int) (y : Int) (x : Int) (p : Int) (l : (List PointF)),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((PointFArray.seg p x y l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.missing_i p i x y l))
    ) ** (
    ALL v : PointF, ALL __default_PointF : PointF, 
(
      TT &&
      (“ (v = (Znth (i - x) l __default_PointF)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((store_pointf (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) v)))
      )

noncomputable def pointf_array_strategy8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (x : Int) (y : Int) (z : Int) (l1 : (List PointF)) (p : Int) (l2 : (List PointF)),
    TT &&
    (“ (y <= z) ”) &&
    (“ (x <= y) ”) &&
    emp **
    ((PointFArray.seg p x y l1)) **
    ((PointFArray.seg p y z l2))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l3 : (List PointF), 
(
      TT &&
      (“ (l3 = (@List.append PointF l1 l2)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((PointFArray.seg p x z l3)))
      )

noncomputable def pointf_array_strategy9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (x : Int) (y : Int) (z : Int) (p : Int) (l3 : (List PointF)),
    TT &&
    (“ (y <= z) ”) &&
    (“ (x <= y) ”) &&
    emp **
    ((PointFArray.seg p x z l3))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l1 : (List PointF), ALL l2 : (List PointF), 
(
      TT &&
      (“ (l3 = (@List.append PointF l1 l2)) ”) &&
      (“ ((@Zlength PointF l1) = (y - x)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((PointFArray.seg p x y l1)) **
      ((PointFArray.seg p y z l2)))
      )

noncomputable def pointf_array_strategy10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL l : (List PointF), ALL p : Int, ALL x : Int, 
(
    TT &&
    (“ (l = (@List.nil PointF)) ”) &&
    emp) -* (
    TT &&
    emp **
    ((PointFArray.seg p x x l)))
    )

noncomputable def pointf_array_strategy13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) < n) ”) &&
    emp **
    ((PointFArray.undef_full p n))
    |--
    (
    TT &&
    emp **
    ((PointFArray.undef_seg p (1 : Int) n))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + (0 : Int) * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "x"))) # Float |->_)) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + (0 : Int) * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "y"))) # Float |->_)))
    )

noncomputable def pointf_array_strategy15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (x : Int) (y : Int) (p : Int),
    TT &&
    (“ (x < y) ”) &&
    emp **
    ((PointFArray.undef_seg p x y))
    |--
    (
    TT &&
    emp **
    ((PointFArray.undef_seg p (x + (1 : Int)) y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + x * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "x"))) # Float |->_)) **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + x * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "y"))) # Float |->_)))
    )

noncomputable def pointf_array_strategy29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (a : PointF),
    TT &&
    emp **
    ((store_pointf p a))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL b : PointF, 
(
      TT &&
      (“ (a = b) ”) &&
      emp) -* (
      TT &&
      emp **
      ((store_pointf p b)))
      )

noncomputable def pointf_array_strategy28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (n : Int) (m : Int) (p : Int),
    TT &&
    (“ (n = m) ”) &&
    emp **
    ((PointFArray.undef_full p n))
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
    ((PointFArray.undef_full p m)))
    )

noncomputable def pointf_array_strategy2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (i : Int) (n : Int) (__default_PointF : PointF) (p : Int) (l : (List PointF)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((store_pointf (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (Znth i l __default_PointF))) **
    ((PointFArray.missing_i p i (0 : Int) n l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.full p n l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (i : Int) (y : Int) (x : Int) (__default_PointF : PointF) (p : Int) (l : (List PointF)),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((store_pointf (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (Znth (i - x) l __default_PointF))) **
    ((PointFArray.missing_i p i x y l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.seg p x y l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (x : Int) (z : Int) (y : Int) (a : PointF) (p : Int),
    TT &&
    (“ (y = (x + (1 : Int))) ”) &&
    (“ (x < z) ”) &&
    emp **
    ((store_pointf (p + x * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) a)) **
    ((PointFArray.undef_seg p y z))
    |--
    (
    TT &&
    emp **
    ((PointFArray.undef_seg p x z))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (x : Int) (y : Int) (l : (List PointF)) (p : Int) (a : PointF),
    TT &&
    (“ (x <= y) ”) &&
    emp **
    ((PointFArray.seg p x y l)) **
    ((store_pointf (p + y * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) a))
    |--
    (
    TT &&
    emp **
    ((PointFArray.seg p x (y + (1 : Int)) (@List.append PointF l (@List.cons PointF a (@List.nil PointF)))))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) < n) ”) &&
    emp **
    ((PointFArray.undef_full p n))
    |--
    (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + (0 : Int) * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "y"))) # Float |->_)) **
    ((PointFArray.undef_seg p (1 : Int) n))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + (0 : Int) * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "x"))) # Float |->_)))
    )

noncomputable def pointf_array_strategy16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (x : Int) (y : Int) (p : Int),
    TT &&
    (“ (x < y) ”) &&
    emp **
    ((PointFArray.undef_seg p x y))
    |--
    (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + x * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "y"))) # Float |->_)) **
    ((PointFArray.undef_seg p (x + (1 : Int)) y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + x * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "x"))) # Float |->_)))
    )

noncomputable def pointf_array_strategy30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (a : PointF),
    TT &&
    emp **
    ((store_pointf p a))
    |--
    (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "PointF")) "y"))) # Float |-> ((pointf_get_y a))))
    ) ** (
    ALL vx : fp32, 
(
      TT &&
      (“ (vx = (pointf_get_x a)) ”) &&
      emp) -* (
      TT &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "PointF")) "x"))) # Float |-> (vx))))
      )

noncomputable def pointf_array_strategy31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (p : Int) (a : PointF),
    TT &&
    emp **
    ((store_pointf p a))
    |--
    (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "PointF")) "x"))) # Float |-> ((pointf_get_x a))))
    ) ** (
    ALL vy : fp32, 
(
      TT &&
      (“ (vy = (pointf_get_y a)) ”) &&
      emp) -* (
      TT &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_struct "PointF")) "y"))) # Float |-> (vy))))
      )

noncomputable def pointf_array_strategy21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (i : Int) (n : Int) (__default_PointF : PointF) (p : Int) (l : (List PointF)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((PointFArray.full p n l))
    |--
    (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "y"))) # Float |-> ((pointf_get_y (Znth i l __default_PointF))))) **
    ((PointFArray.missing_i p i (0 : Int) n l))
    ) ** (
    ALL vx : fp32, 
(
      TT &&
      (“ (vx = (pointf_get_x (Znth i l __default_PointF))) ”) &&
      emp) -* (
      TT &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "x"))) # Float |-> (vx))))
      )

noncomputable def pointf_array_strategy22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (i : Int) (n : Int) (__default_PointF : PointF) (p : Int) (l : (List PointF)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((PointFArray.full p n l))
    |--
    (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "x"))) # Float |-> ((pointf_get_x (Znth i l __default_PointF))))) **
    ((PointFArray.missing_i p i (0 : Int) n l))
    ) ** (
    ALL vy : fp32, 
(
      TT &&
      (“ (vy = (pointf_get_y (Znth i l __default_PointF))) ”) &&
      emp) -* (
      TT &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "y"))) # Float |-> (vy))))
      )

noncomputable def pointf_array_strategy23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (i : Int) (y : Int) (x : Int) (__default_PointF : PointF) (p : Int) (l : (List PointF)),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((PointFArray.seg p x y l))
    |--
    (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "y"))) # Float |-> ((pointf_get_y (Znth (i - x) l __default_PointF))))) **
    ((PointFArray.missing_i p i x y l))
    ) ** (
    ALL vx : fp32, 
(
      TT &&
      (“ (vx = (pointf_get_x (Znth (i - x) l __default_PointF))) ”) &&
      emp) -* (
      TT &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "x"))) # Float |-> (vx))))
      )

noncomputable def pointf_array_strategy24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (i : Int) (y : Int) (x : Int) (__default_PointF : PointF) (p : Int) (l : (List PointF)),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((PointFArray.seg p x y l))
    |--
    (
    TT &&
    emp **
    (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "x"))) # Float |-> ((pointf_get_x (Znth (i - x) l __default_PointF))))) **
    ((PointFArray.missing_i p i x y l))
    ) ** (
    ALL vy : fp32, 
(
      TT &&
      (“ (vy = (pointf_get_y (Znth (i - x) l __default_PointF))) ”) &&
      emp) -* (
      TT &&
      emp **
      (((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) (FET_struct "PointF")) "y"))) # Float |-> (vy))))
      )

noncomputable def pointf_array_strategy3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (i : Int) (n : Int) (v : PointF) (p : Int) (l : (List PointF)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((store_pointf (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) v)) **
    ((PointFArray.missing_i p i (0 : Int) n l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.full p n (@replace_Znth PointF i v l)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def pointf_array_strategy12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
    forall (i : Int) (y : Int) (x : Int) (v : PointF) (p : Int) (l : (List PointF)),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((store_pointf (p + i * (SimpleC.SL.CNotation.sizeof_front_end_type (FET_struct "PointF"))) v)) **
    ((PointFArray.missing_i p i x y l))
    |--
    (
    TT &&
    emp **
    ((PointFArray.seg p x y (@replace_Znth PointF (i - x) v l)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

structure pointf_array_Strategy_Correct [programVariables : CEnv] : Type where
  pointf_array_strategy20_correctness : pointf_array_strategy20 (programVariables := programVariables)
  pointf_array_strategy25_correctness : pointf_array_strategy25 (programVariables := programVariables)
  pointf_array_strategy26_correctness : pointf_array_strategy26 (programVariables := programVariables)
  pointf_array_strategy34_correctness : pointf_array_strategy34 (programVariables := programVariables)
  pointf_array_strategy35_correctness : pointf_array_strategy35 (programVariables := programVariables)
  pointf_array_strategy19_correctness : pointf_array_strategy19 (programVariables := programVariables)
  pointf_array_strategy1_correctness : pointf_array_strategy1 (programVariables := programVariables)
  pointf_array_strategy4_correctness : pointf_array_strategy4 (programVariables := programVariables)
  pointf_array_strategy5_correctness : pointf_array_strategy5 (programVariables := programVariables)
  pointf_array_strategy6_correctness : pointf_array_strategy6 (programVariables := programVariables)
  pointf_array_strategy7_correctness : pointf_array_strategy7 (programVariables := programVariables)
  pointf_array_strategy8_correctness : pointf_array_strategy8 (programVariables := programVariables)
  pointf_array_strategy9_correctness : pointf_array_strategy9 (programVariables := programVariables)
  pointf_array_strategy10_correctness : pointf_array_strategy10 (programVariables := programVariables)
  pointf_array_strategy13_correctness : pointf_array_strategy13 (programVariables := programVariables)
  pointf_array_strategy15_correctness : pointf_array_strategy15 (programVariables := programVariables)
  pointf_array_strategy29_correctness : pointf_array_strategy29 (programVariables := programVariables)
  pointf_array_strategy28_correctness : pointf_array_strategy28 (programVariables := programVariables)
  pointf_array_strategy2_correctness : pointf_array_strategy2 (programVariables := programVariables)
  pointf_array_strategy11_correctness : pointf_array_strategy11 (programVariables := programVariables)
  pointf_array_strategy17_correctness : pointf_array_strategy17 (programVariables := programVariables)
  pointf_array_strategy18_correctness : pointf_array_strategy18 (programVariables := programVariables)
  pointf_array_strategy14_correctness : pointf_array_strategy14 (programVariables := programVariables)
  pointf_array_strategy16_correctness : pointf_array_strategy16 (programVariables := programVariables)
  pointf_array_strategy30_correctness : pointf_array_strategy30 (programVariables := programVariables)
  pointf_array_strategy31_correctness : pointf_array_strategy31 (programVariables := programVariables)
  pointf_array_strategy21_correctness : pointf_array_strategy21 (programVariables := programVariables)
  pointf_array_strategy22_correctness : pointf_array_strategy22 (programVariables := programVariables)
  pointf_array_strategy23_correctness : pointf_array_strategy23 (programVariables := programVariables)
  pointf_array_strategy24_correctness : pointf_array_strategy24 (programVariables := programVariables)
  pointf_array_strategy3_correctness : pointf_array_strategy3 (programVariables := programVariables)
  pointf_array_strategy12_correctness : pointf_array_strategy12 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal
