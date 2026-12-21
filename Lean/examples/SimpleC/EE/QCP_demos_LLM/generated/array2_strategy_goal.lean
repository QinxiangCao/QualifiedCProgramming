import SimpleC.SL.LeanPrinterPrelude

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.array2_strategy_goal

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

local instance array2_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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


noncomputable def array2_strategy1 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (j : Int) (m : Int) (i : Int) (n : Int) (__default_app1_Z : (List Int)) (p : Int) (rows : (List (List Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    emp **
    ((intArray2.full p n m rows))
    |--
    (
    TT &&
    emp **
    ((intArray2.missing_i p i (0 : Int) n m rows)) **
    ((intArray.missing_i (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) j (0 : Int) m (Znth i rows __default_app1_Z)))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = (@Znth Int j (Znth i rows __default_app1_Z) (0 : Int))) ”) &&
      emp) -* (
      TT &&
      emp **
      ((((p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |-> (v))))
      )

noncomputable def array2_strategy6 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (j : Int) (m : Int) (i : Int) (n : Int) (__default_app1_Z : (List Int)) (p : Int) (rows : (List (List Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    emp **
    ((intArray2.full p n m rows))
    |--
    (
    TT &&
    emp **
    ((intArray2.missing_i p i (0 : Int) n m rows)) **
    ((intArray.missing_i (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) j (0 : Int) m (Znth i rows __default_app1_Z)))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = (@Znth Int j (Znth i rows __default_app1_Z) (0 : Int))) ”) &&
      emp) -* (
      TT &&
      emp **
      (((p + ((i * m) + j) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |-> (v))))
      )

noncomputable def array2_strategy7 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (w : Int) (m : Int) (n : Int) (i : Int) (j : Int) (__default_app1_Z : (List Int)) (p : Int) (rows : (List (List Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    (“ (w = m) ”) &&
    emp **
    ((intArray2.full p n m rows))
    |--
    (
    TT &&
    emp **
    ((intArray2.missing_i p i (0 : Int) n m rows)) **
    ((intArray.missing_i (p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_int) * w)) j (0 : Int) m (Znth i rows __default_app1_Z)))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = (@Znth Int j (Znth i rows __default_app1_Z) (0 : Int))) ”) &&
      emp) -* (
      TT &&
      emp **
      ((((p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_int) * w)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |-> (v))))
      )

noncomputable def array2_strategy4 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (m : Int) (rows1 : (List (List Int))) (n : Int),
    TT &&
    emp **
    ((intArray2.full p n m rows1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL rows2 : (List (List Int)), 
(
      TT &&
      (“ (rows1 = rows2) ”) &&
      emp) -* (
      TT &&
      emp **
      ((intArray2.full p n m rows2)))
      )

noncomputable def array2_strategy5 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (lo : Int) (m : Int) (rows : (List (List Int))) (hi : Int) (i : Int),
    TT &&
    emp **
    ((intArray2.missing_i p i lo hi m rows))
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
    ((intArray2.missing_i p i lo hi m rows)))
    )

noncomputable def array2_strategy2 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (m : Int) (p : Int) (__default_app1_Z : (List Int)) (rows : (List (List Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((intArray2.missing_i p i (0 : Int) n m rows)) **
    ((intArray.full (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) m (Znth i rows __default_app1_Z)))
    |--
    (
    TT &&
    emp **
    ((intArray2.full p n m rows))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def array2_strategy8 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (w : Int) (m : Int) (n : Int) (i : Int) (p : Int) (__default_app1_Z : (List Int)) (rows : (List (List Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ (w = m) ”) &&
    emp **
    ((intArray2.missing_i p i (0 : Int) n m rows)) **
    ((intArray.full (p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_int) * w)) m (Znth i rows __default_app1_Z)))
    |--
    (
    TT &&
    emp **
    ((intArray2.full p n m rows))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def array2_strategy9 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (m : Int) (p : Int) (__default_app1_Z : (List Int)) (rows : (List (List Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((intArray2.missing_i p i (0 : Int) n m rows)) **
    ((intArray.full (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) m (Znth i rows __default_app1_Z)))
    |--
    (
    TT &&
    emp **
    ((intArray2.full p n m rows))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def array2_strategy10 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (rows : (List (List Int))) (m : Int) (p : Int) (row : (List Int)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((intArray2.missing_i p i (0 : Int) n m rows)) **
    ((intArray.full (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) m row))
    |--
    (
    TT &&
    emp **
    ((intArray2.full p n m (@replace_Znth (List Int) i row rows)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def array2_strategy11 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (w : Int) (m : Int) (n : Int) (i : Int) (rows : (List (List Int))) (p : Int) (row : (List Int)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ (w = m) ”) &&
    emp **
    ((intArray2.missing_i p i (0 : Int) n m rows)) **
    ((intArray.full (p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_int) * w)) m row))
    |--
    (
    TT &&
    emp **
    ((intArray2.full p n m (@replace_Znth (List Int) i row rows)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def array2_strategy12 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (rows : (List (List Int))) (m : Int) (p : Int) (row : (List Int)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((intArray2.missing_i p i (0 : Int) n m rows)) **
    ((intArray.full (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) m row))
    |--
    (
    TT &&
    emp **
    ((intArray2.full p n m (@replace_Znth (List Int) i row rows)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

structure array2_Strategy_Correct [programVariables : CEnv] : Type where
  array2_strategy1_correctness : array2_strategy1 (programVariables := programVariables)
  array2_strategy6_correctness : array2_strategy6 (programVariables := programVariables)
  array2_strategy7_correctness : array2_strategy7 (programVariables := programVariables)
  array2_strategy4_correctness : array2_strategy4 (programVariables := programVariables)
  array2_strategy5_correctness : array2_strategy5 (programVariables := programVariables)
  array2_strategy2_correctness : array2_strategy2 (programVariables := programVariables)
  array2_strategy8_correctness : array2_strategy8 (programVariables := programVariables)
  array2_strategy9_correctness : array2_strategy9 (programVariables := programVariables)
  array2_strategy10_correctness : array2_strategy10 (programVariables := programVariables)
  array2_strategy11_correctness : array2_strategy11 (programVariables := programVariables)
  array2_strategy12_correctness : array2_strategy12 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.array2_strategy_goal
