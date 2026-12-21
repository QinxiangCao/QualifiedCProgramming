import SimpleC.SL.LeanPrinterPrelude

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal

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

local instance undef_ushort_array_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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


noncomputable def undef_ushort_array_strategy13 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (y : Int) (x : Int) (p : Int),
    TT &&
    (“ (i = x) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((ushortArray.undef_missing_i p i x y))
    |--
    (
    TT &&
    emp **
    ((ushortArray.undef_seg p (x + (1 : Int)) y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def undef_ushort_array_strategy14 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (i : Int) (y : Int) (p : Int),
    TT &&
    (“ ((i + (1 : Int)) = y) ”) &&
    (“ (x <= i) ”) &&
    emp **
    ((ushortArray.undef_missing_i p i x y))
    |--
    (
    TT &&
    emp **
    ((ushortArray.undef_seg p x i))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def undef_ushort_array_strategy16 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (n : Int),
    TT &&
    emp **
    ((ushortArray.undef_full p n))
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

noncomputable def undef_ushort_array_strategy17 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (y : Int) (x : Int),
    TT &&
    emp **
    ((ushortArray.undef_seg p x y))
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
    ((ushortArray.undef_seg p x y)))
    )

noncomputable def undef_ushort_array_strategy3 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (y : Int) (p : Int),
    TT &&
    (“ (x < y) ”) &&
    emp **
    ((ushortArray.undef_seg p x y))
    |--
    (
    TT &&
    emp **
    ((ushortArray.undef_seg p (x + (1 : Int)) y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((p + x * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |->_)))
    )

noncomputable def undef_ushort_array_strategy4 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (y : Int) (x : Int) (p : Int),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((ushortArray.undef_seg p x y))
    |--
    (
    TT &&
    emp **
    ((ushortArray.undef_missing_i p i x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((p + i * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |->_)))
    )

noncomputable def undef_ushort_array_strategy6 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (y : Int) (z : Int) (p : Int),
    TT &&
    (“ (y <= z) ”) &&
    (“ (x <= y) ”) &&
    emp **
    ((ushortArray.undef_seg p x y)) **
    ((ushortArray.undef_seg p y z))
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
    ((ushortArray.undef_seg p x z)))
    )

noncomputable def undef_ushort_array_strategy7 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (y : Int) (z : Int) (p : Int),
    TT &&
    (“ (y <= z) ”) &&
    (“ (x <= y) ”) &&
    emp **
    ((ushortArray.undef_seg p x z))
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
    ((ushortArray.undef_seg p x y)) **
    ((ushortArray.undef_seg p y z)))
    )

noncomputable def undef_ushort_array_strategy8 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL p : Int, ALL x : Int, 
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((ushortArray.undef_seg p x x)))
    )

noncomputable def undef_ushort_array_strategy9 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (n : Int),
    TT &&
    emp **
    ((ushortArray.undef_full p n))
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
    ((ushortArray.undef_seg p (0 : Int) n)))
    )

noncomputable def undef_ushort_array_strategy10 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (n : Int),
    TT &&
    (“ (n = (0 : Int)) ”) &&
    emp
    |--
    (
    TT &&
    emp
    ) ** (
    ALL p : Int, 
(
      TT &&
      emp) -* (
      TT &&
      emp **
      ((ushortArray.undef_full p n)))
      )

noncomputable def undef_ushort_array_strategy11 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x : Int) (y : Int) (p : Int),
    TT &&
    (“ (x = y) ”) &&
    emp **
    ((ushortArray.undef_seg p x y))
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

noncomputable def undef_ushort_array_strategy12 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (x1 : Int) (x : Int) (y : Int) (y1 : Int) (p : Int),
    TT &&
    (“ (y1 = y) ”) &&
    (“ (x1 = x) ”) &&
    emp **
    ((ushortArray.undef_seg p x y))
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
    ((ushortArray.undef_seg p x1 y1)))
    )

noncomputable def undef_ushort_array_strategy15 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) < n) ”) &&
    emp **
    ((ushortArray.undef_full p n))
    |--
    (
    TT &&
    emp **
    ((ushortArray.undef_seg p (1 : Int) n))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((p + (0 : Int) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |->_)))
    )

noncomputable def undef_ushort_array_strategy2 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((ushortArray.undef_missing_i p i (0 : Int) n)) **
    (((p + i * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |->_))
    |--
    (
    TT &&
    emp **
    ((ushortArray.undef_full p n))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def undef_ushort_array_strategy5 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (y : Int) (x : Int) (p : Int),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((ushortArray.undef_missing_i p i x y)) **
    (((p + i * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |->_))
    |--
    (
    TT &&
    emp **
    ((ushortArray.undef_seg p x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def undef_ushort_array_strategy1 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((ushortArray.undef_full p n))
    |--
    (
    TT &&
    emp **
    ((ushortArray.undef_missing_i p i (0 : Int) n))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((p + i * (SimpleC.SL.CNotation.sizeof_front_end_type FET_ushort)) # USHORT |->_)))
    )

structure undef_ushort_array_Strategy_Correct [programVariables : CEnv] : Type where
  undef_ushort_array_strategy13_correctness : undef_ushort_array_strategy13 (programVariables := programVariables)
  undef_ushort_array_strategy14_correctness : undef_ushort_array_strategy14 (programVariables := programVariables)
  undef_ushort_array_strategy16_correctness : undef_ushort_array_strategy16 (programVariables := programVariables)
  undef_ushort_array_strategy17_correctness : undef_ushort_array_strategy17 (programVariables := programVariables)
  undef_ushort_array_strategy3_correctness : undef_ushort_array_strategy3 (programVariables := programVariables)
  undef_ushort_array_strategy4_correctness : undef_ushort_array_strategy4 (programVariables := programVariables)
  undef_ushort_array_strategy6_correctness : undef_ushort_array_strategy6 (programVariables := programVariables)
  undef_ushort_array_strategy7_correctness : undef_ushort_array_strategy7 (programVariables := programVariables)
  undef_ushort_array_strategy8_correctness : undef_ushort_array_strategy8 (programVariables := programVariables)
  undef_ushort_array_strategy9_correctness : undef_ushort_array_strategy9 (programVariables := programVariables)
  undef_ushort_array_strategy10_correctness : undef_ushort_array_strategy10 (programVariables := programVariables)
  undef_ushort_array_strategy11_correctness : undef_ushort_array_strategy11 (programVariables := programVariables)
  undef_ushort_array_strategy12_correctness : undef_ushort_array_strategy12 (programVariables := programVariables)
  undef_ushort_array_strategy15_correctness : undef_ushort_array_strategy15 (programVariables := programVariables)
  undef_ushort_array_strategy2_correctness : undef_ushort_array_strategy2 (programVariables := programVariables)
  undef_ushort_array_strategy5_correctness : undef_ushort_array_strategy5 (programVariables := programVariables)
  undef_ushort_array_strategy1_correctness : undef_ushort_array_strategy1 (programVariables := programVariables)

end SimpleC.Verification.BuiltIn.undef_ushort_array_strategy_goal
