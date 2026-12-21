import SimpleC.SL.LeanPrinterPrelude

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.Verification.BuiltIn.mixed_ushort_array_strategy_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance mixed_ushort_array_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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


noncomputable def mixed_ushort_array_strategy101 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (l : (List (@Option Int))) (n : Int) (p : Int),
    TT &&
    emp **
    ((ushortArray.mixed_full p n l))
    |--
    (
    TT &&
    (“ ((@Zlength (@Option Int) l) = n) ”) &&
    emp **
    ((ushortArray.mixed_full p n l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_ushort_array_strategy102 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (l : (List (@Option Int))) (x : Int) (y : Int) (p : Int),
    TT &&
    emp **
    ((ushortArray.mixed_seg p x y l))
    |--
    (
    TT &&
    (“ ((@Zlength (@Option Int) l) = (y - x)) ”) &&
    emp **
    ((ushortArray.mixed_seg p x y l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_ushort_array_strategy103 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (l : (List (@Option Int))) (x : Int) (y : Int) (p : Int) (i : Int),
    TT &&
    emp **
    ((ushortArray.mixed_missing_i p i x y l))
    |--
    (
    TT &&
    (“ ((@Zlength (@Option Int) l) = (y - x)) ”) &&
    emp **
    ((ushortArray.mixed_missing_i p i x y l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_ushort_array_strategy1 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (p : Int) (l : (List (@Option Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((ushortArray.mixed_full p n l))
    |--
    (
    TT &&
    emp **
    ((ushortArray.mixed_missing_i p i (0 : Int) n l))
    ) ** (
    ALL v : Int, ALL v1 : Int, ALL __default_app1_Z : (@Option Int), 
(
      TT &&
      (“ ((Znth i l __default_app1_Z) = (@Option.some Int v1)) ”) &&
      (“ (v = v1) ”) &&
      emp) -* (
      TT &&
      emp **
      (((p + i * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |-> (v))))
      )

noncomputable def mixed_ushort_array_strategy4 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (l1 : (List (@Option Int))) (n : Int),
    TT &&
    emp **
    ((ushortArray.mixed_full p n l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l2 : (List (@Option Int)), 
(
      TT &&
      (“ (l1 = l2) ”) &&
      emp) -* (
      TT &&
      emp **
      ((ushortArray.mixed_full p n l2)))
      )

noncomputable def mixed_ushort_array_strategy5 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (v : Int) (l : (List (@Option Int))) (n : Int) (i : Int),
    TT &&
    emp **
    ((ushortArray.mixed_missing_i p i v n l))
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
    ((ushortArray.mixed_missing_i p i v n l)))
    )

noncomputable def mixed_ushort_array_strategy6 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (y : Int) (l1 : (List (@Option Int))) (x : Int),
    TT &&
    emp **
    ((ushortArray.mixed_seg p x y l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l2 : (List (@Option Int)), 
(
      TT &&
      (“ (l1 = l2) ”) &&
      emp) -* (
      TT &&
      emp **
      ((ushortArray.mixed_seg p x y l2)))
      )

noncomputable def mixed_ushort_array_strategy7 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (y : Int) (x : Int) (p : Int) (l : (List (@Option Int))),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((ushortArray.mixed_seg p x y l))
    |--
    (
    TT &&
    emp **
    ((ushortArray.mixed_missing_i p i x y l))
    ) ** (
    ALL v : Int, ALL v1 : Int, ALL __default_app1_Z : (@Option Int), 
(
      TT &&
      (“ ((@Option.some Int v1) = (Znth (i - x) l __default_app1_Z)) ”) &&
      (“ (v = v1) ”) &&
      emp) -* (
      TT &&
      emp **
      (((p + i * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |-> (v))))
      )

noncomputable def mixed_ushort_array_strategy8 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (y : Int) (z : Int) (l1 : (List (@Option Int))) (p : Int) (l2 : (List (@Option Int))),
    TT &&
    (“ (y <= z) ”) &&
    (“ (x <= y) ”) &&
    emp **
    ((ushortArray.mixed_seg p x y l1)) **
    ((ushortArray.mixed_seg p y z l2))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l3 : (List (@Option Int)), 
(
      TT &&
      (“ (l3 = (@List.append (@Option Int) l1 l2)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((ushortArray.mixed_seg p x z l3)))
      )

noncomputable def mixed_ushort_array_strategy9 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (y : Int) (z : Int) (p : Int) (l3 : (List (@Option Int))),
    TT &&
    (“ (y <= z) ”) &&
    (“ (x <= y) ”) &&
    emp **
    ((ushortArray.mixed_seg p x z l3))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l1 : (List (@Option Int)), ALL l2 : (List (@Option Int)), 
(
      TT &&
      (“ (l3 = (@List.append (@Option Int) l1 l2)) ”) &&
      (“ ((@Zlength (@Option Int) l1) = (y - x)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((ushortArray.mixed_seg p x y l1)) **
      ((ushortArray.mixed_seg p y z l2)))
      )

noncomputable def mixed_ushort_array_strategy10 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL l : (List (@Option Int)), ALL p : Int, ALL x : Int, 
(
    TT &&
    (“ (l = (@List.nil (@Option Int))) ”) &&
    emp) -* (
    TT &&
    emp **
    ((ushortArray.mixed_seg p x x l)))
    )

noncomputable def mixed_ushort_array_strategy13 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (p : Int) (l : (List (@Option Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((ushortArray.mixed_full p n l))
    |--
    (
    TT &&
    emp **
    ((ushortArray.mixed_missing_i p i (0 : Int) n l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((p + i * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |->_)))
    )

noncomputable def mixed_ushort_array_strategy104 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (l : (List (@Option Int))) (n : Int),
    TT &&
    emp **
    ((ushortArray.mixed_full p n l))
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
    ((ushortArray.undef_full p n)))
    )

noncomputable def mixed_ushort_array_strategy2 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (v : Int) (l : (List (@Option Int))) (i : Int) (__default_app1_Z : (@Option Int)) (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((@Option.some Int v) = (Znth i l __default_app1_Z)) ”) &&
    emp **
    ((ushortArray.mixed_missing_i p i (0 : Int) n l)) **
    (((p + i * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |-> (v)))
    |--
    (
    TT &&
    emp **
    ((ushortArray.mixed_full p n l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_ushort_array_strategy11 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (v : Int) (l : (List (@Option Int))) (x : Int) (i : Int) (__default_app1_Z : (@Option Int)) (y : Int) (p : Int),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    (“ ((@Option.some Int v) = (Znth (i - x) l __default_app1_Z)) ”) &&
    emp **
    ((ushortArray.mixed_missing_i p i x y l)) **
    (((p + i * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |-> (v)))
    |--
    (
    TT &&
    emp **
    ((ushortArray.mixed_seg p x y l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_ushort_array_strategy3 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (l : (List (@Option Int))) (v : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((ushortArray.mixed_missing_i p i (0 : Int) n l)) **
    (((p + i * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |-> (v)))
    |--
    (
    TT &&
    emp **
    ((ushortArray.mixed_full p n (@replace_Znth (@Option Int) i (@Option.some Int v) l)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_ushort_array_strategy14 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (l : (List (@Option Int))) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((ushortArray.mixed_missing_i p i (0 : Int) n l)) **
    (((p + i * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |->_))
    |--
    (
    TT &&
    emp **
    ((ushortArray.mixed_full p n (@replace_Znth (@Option Int) i (@Option.none Int) l)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_ushort_array_strategy12 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (y : Int) (x : Int) (l : (List (@Option Int))) (v : Int) (p : Int),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((ushortArray.mixed_missing_i p i x y l)) **
    (((p + i * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |-> (v)))
    |--
    (
    TT &&
    emp **
    ((ushortArray.mixed_seg p x y (@replace_Znth (@Option Int) (i - x) (@Option.some Int v) l)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_ushort_array_strategy15 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (v : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((ushortArray.undef_missing_i p i (0 : Int) n)) **
    (((p + i * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |-> (v)))
    |--
    (
    TT &&
    emp **
    ((ushortArray.mixed_full p n (@replace_Znth (@Option Int) i (@Option.some Int v) (@repeat_Z (@Option Int) (@Option.none Int) n))))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def mixed_ushort_array_strategy16 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (y : Int) (x : Int) (v : Int) (p : Int),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((ushortArray.undef_missing_i p i x y)) **
    (((p + i * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |-> (v)))
    |--
    (
    TT &&
    emp **
    ((ushortArray.mixed_seg p x y (@replace_Znth (@Option Int) (i - x) (@Option.some Int v) (@repeat_Z (@Option Int) (@Option.none Int) (y - x)))))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

structure mixed_ushort_array_Strategy_Correct [programVariables : CEnv] : Type where
  mixed_ushort_array_strategy101_correctness : mixed_ushort_array_strategy101 (programVariables := programVariables)
  mixed_ushort_array_strategy102_correctness : mixed_ushort_array_strategy102 (programVariables := programVariables)
  mixed_ushort_array_strategy103_correctness : mixed_ushort_array_strategy103 (programVariables := programVariables)
  mixed_ushort_array_strategy1_correctness : mixed_ushort_array_strategy1 (programVariables := programVariables)
  mixed_ushort_array_strategy4_correctness : mixed_ushort_array_strategy4 (programVariables := programVariables)
  mixed_ushort_array_strategy5_correctness : mixed_ushort_array_strategy5 (programVariables := programVariables)
  mixed_ushort_array_strategy6_correctness : mixed_ushort_array_strategy6 (programVariables := programVariables)
  mixed_ushort_array_strategy7_correctness : mixed_ushort_array_strategy7 (programVariables := programVariables)
  mixed_ushort_array_strategy8_correctness : mixed_ushort_array_strategy8 (programVariables := programVariables)
  mixed_ushort_array_strategy9_correctness : mixed_ushort_array_strategy9 (programVariables := programVariables)
  mixed_ushort_array_strategy10_correctness : mixed_ushort_array_strategy10 (programVariables := programVariables)
  mixed_ushort_array_strategy13_correctness : mixed_ushort_array_strategy13 (programVariables := programVariables)
  mixed_ushort_array_strategy104_correctness : mixed_ushort_array_strategy104 (programVariables := programVariables)
  mixed_ushort_array_strategy2_correctness : mixed_ushort_array_strategy2 (programVariables := programVariables)
  mixed_ushort_array_strategy11_correctness : mixed_ushort_array_strategy11 (programVariables := programVariables)
  mixed_ushort_array_strategy3_correctness : mixed_ushort_array_strategy3 (programVariables := programVariables)
  mixed_ushort_array_strategy14_correctness : mixed_ushort_array_strategy14 (programVariables := programVariables)
  mixed_ushort_array_strategy12_correctness : mixed_ushort_array_strategy12 (programVariables := programVariables)
  mixed_ushort_array_strategy15_correctness : mixed_ushort_array_strategy15 (programVariables := programVariables)
  mixed_ushort_array_strategy16_correctness : mixed_ushort_array_strategy16 (programVariables := programVariables)

end SimpleC.Verification.BuiltIn.mixed_ushort_array_strategy_goal
