import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal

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

local instance array2_ext_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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


noncomputable def array2_ext_strategy1 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (j : Int) (m : Int) (i : Int) (n : Int) (__default_app1_app1_Z : (List (@Option Int))) (p : Int) (rows : (List (List (@Option Int)))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    emp **
    ((intArray2.mixed_full p n m rows))
    |--
    (
    TT &&
    emp **
    ((intArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((intArray.mixed_missing_i (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) j (0 : Int) m (Znth i rows __default_app1_app1_Z)))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  (Znth i rows __default_app1_app1_Z) j)) ”) &&
      (“ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i rows __default_app1_app1_Z) j) ”) &&
      emp) -* (
      TT &&
      emp **
      ((((p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |-> (v))))
      )

noncomputable def array2_ext_strategy2 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (j : Int) (m : Int) (i : Int) (n : Int) (__default_app1_app1_Z : (List (@Option Int))) (p : Int) (rows : (List (List (@Option Int)))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    emp **
    ((intArray2.mixed_full p n m rows))
    |--
    (
    TT &&
    emp **
    ((intArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((intArray.mixed_missing_i (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) j (0 : Int) m (Znth i rows __default_app1_app1_Z)))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  (Znth i rows __default_app1_app1_Z) j)) ”) &&
      (“ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i rows __default_app1_app1_Z) j) ”) &&
      emp) -* (
      TT &&
      emp **
      (((p + ((i * m) + j) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |-> (v))))
      )

noncomputable def array2_ext_strategy3 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (w : Int) (m : Int) (n : Int) (i : Int) (j : Int) (__default_app1_app1_Z : (List (@Option Int))) (p : Int) (rows : (List (List (@Option Int)))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    (“ (w = m) ”) &&
    emp **
    ((intArray2.mixed_full p n m rows))
    |--
    (
    TT &&
    emp **
    ((intArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((intArray.mixed_missing_i (p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_int) * w)) j (0 : Int) m (Znth i rows __default_app1_app1_Z)))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  (Znth i rows __default_app1_app1_Z) j)) ”) &&
      (“ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i rows __default_app1_app1_Z) j) ”) &&
      emp) -* (
      TT &&
      emp **
      ((((p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_int) * w)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |-> (v))))
      )

noncomputable def array2_ext_strategy4 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (j : Int) (m : Int) (i : Int) (n : Int) (__default_app1_app1_Z : (List (@Option Int))) (p : Int) (rows : (List (List (@Option Int)))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    emp **
    ((intArray2.mixed_full p n m rows))
    |--
    (
    TT &&
    emp **
    ((intArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((intArray.mixed_missing_i (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) j (0 : Int) m (Znth i rows __default_app1_app1_Z)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((((p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |->_)))
    )

noncomputable def array2_ext_strategy5 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (j : Int) (m : Int) (i : Int) (n : Int) (__default_app1_app1_Z : (List (@Option Int))) (p : Int) (rows : (List (List (@Option Int)))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    emp **
    ((intArray2.mixed_full p n m rows))
    |--
    (
    TT &&
    emp **
    ((intArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((intArray.mixed_missing_i (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) j (0 : Int) m (Znth i rows __default_app1_app1_Z)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((p + ((i * m) + j) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |->_)))
    )

noncomputable def array2_ext_strategy6 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (w : Int) (m : Int) (n : Int) (i : Int) (j : Int) (__default_app1_app1_Z : (List (@Option Int))) (p : Int) (rows : (List (List (@Option Int)))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    (“ (w = m) ”) &&
    emp **
    ((intArray2.mixed_full p n m rows))
    |--
    (
    TT &&
    emp **
    ((intArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((intArray.mixed_missing_i (p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_int) * w)) j (0 : Int) m (Znth i rows __default_app1_app1_Z)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((((p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_int) * w)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |->_)))
    )

noncomputable def array2_ext_strategy13 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (m : Int) (rows : (List (List (@Option Int)))) (n : Int),
    TT &&
    emp **
    ((intArray2.mixed_full p n m rows))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l : (List (List Int)), 
(
      TT &&
      (“ (rows = ( SimpleC.EE.LLM_bench.Codeforces.Array2.some_rows  l)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((intArray2.full p n m l)))
      )

noncomputable def array2_ext_strategy14 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (m : Int) (rows : (List (List (@Option Int)))) (n : Int),
    TT &&
    emp **
    ((intArray2.mixed_full p n m rows))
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
    ((intArray2.undef_full p n m)))
    )

noncomputable def array2_ext_strategy15 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (m : Int) (rows : (List (List Int))) (n : Int),
    TT &&
    emp **
    ((intArray2.full p n m rows))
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
    ((intArray2.undef_full p n m)))
    )

noncomputable def array2_ext_strategy19 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (j : Int) (m : Int) (i : Int) (n : Int) (__default_app1_app1_Z : (List (@Option Int))) (p : Int) (rows : (List (List (@Option Int)))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    emp **
    ((charArray2.mixed_full p n m rows))
    |--
    (
    TT &&
    emp **
    ((charArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((charArray.mixed_missing_i (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) j (0 : Int) m (Znth i rows __default_app1_app1_Z)))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  (Znth i rows __default_app1_app1_Z) j)) ”) &&
      (“ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i rows __default_app1_app1_Z) j) ”) &&
      emp) -* (
      TT &&
      emp **
      ((((p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) # CHAR |-> (v))))
      )

noncomputable def array2_ext_strategy20 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (j : Int) (m : Int) (i : Int) (n : Int) (__default_app1_app1_Z : (List (@Option Int))) (p : Int) (rows : (List (List (@Option Int)))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    emp **
    ((charArray2.mixed_full p n m rows))
    |--
    (
    TT &&
    emp **
    ((charArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((charArray.mixed_missing_i (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) j (0 : Int) m (Znth i rows __default_app1_app1_Z)))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  (Znth i rows __default_app1_app1_Z) j)) ”) &&
      (“ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i rows __default_app1_app1_Z) j) ”) &&
      emp) -* (
      TT &&
      emp **
      (((p + ((i * m) + j) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) # CHAR |-> (v))))
      )

noncomputable def array2_ext_strategy21 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (w : Int) (m : Int) (n : Int) (i : Int) (j : Int) (__default_app1_app1_Z : (List (@Option Int))) (p : Int) (rows : (List (List (@Option Int)))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    (“ (w = m) ”) &&
    emp **
    ((charArray2.mixed_full p n m rows))
    |--
    (
    TT &&
    emp **
    ((charArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((charArray.mixed_missing_i (p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_char) * w)) j (0 : Int) m (Znth i rows __default_app1_app1_Z)))
    ) ** (
    ALL v : Int, 
(
      TT &&
      (“ (v = ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  (Znth i rows __default_app1_app1_Z) j)) ”) &&
      (“ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i rows __default_app1_app1_Z) j) ”) &&
      emp) -* (
      TT &&
      emp **
      ((((p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_char) * w)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) # CHAR |-> (v))))
      )

noncomputable def array2_ext_strategy22 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (j : Int) (m : Int) (i : Int) (n : Int) (__default_app1_app1_Z : (List (@Option Int))) (p : Int) (rows : (List (List (@Option Int)))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    emp **
    ((charArray2.mixed_full p n m rows))
    |--
    (
    TT &&
    emp **
    ((charArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((charArray.mixed_missing_i (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) j (0 : Int) m (Znth i rows __default_app1_app1_Z)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((((p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) # CHAR |->_)))
    )

noncomputable def array2_ext_strategy23 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (j : Int) (m : Int) (i : Int) (n : Int) (__default_app1_app1_Z : (List (@Option Int))) (p : Int) (rows : (List (List (@Option Int)))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    emp **
    ((charArray2.mixed_full p n m rows))
    |--
    (
    TT &&
    emp **
    ((charArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((charArray.mixed_missing_i (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) j (0 : Int) m (Znth i rows __default_app1_app1_Z)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((p + ((i * m) + j) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) # CHAR |->_)))
    )

noncomputable def array2_ext_strategy24 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (w : Int) (m : Int) (n : Int) (i : Int) (j : Int) (__default_app1_app1_Z : (List (@Option Int))) (p : Int) (rows : (List (List (@Option Int)))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    (“ (w = m) ”) &&
    emp **
    ((charArray2.mixed_full p n m rows))
    |--
    (
    TT &&
    emp **
    ((charArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((charArray.mixed_missing_i (p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_char) * w)) j (0 : Int) m (Znth i rows __default_app1_app1_Z)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((((p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_char) * w)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) # CHAR |->_)))
    )

noncomputable def array2_ext_strategy31 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (m : Int) (rows : (List (List (@Option Int)))) (n : Int),
    TT &&
    emp **
    ((charArray2.mixed_full p n m rows))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL l : (List (List Int)), 
(
      TT &&
      (“ (rows = ( SimpleC.EE.LLM_bench.Codeforces.Array2.some_rows  l)) ”) &&
      emp) -* (
      TT &&
      emp **
      ((charArray2.full p n m l)))
      )

noncomputable def array2_ext_strategy32 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (m : Int) (rows : (List (List (@Option Int)))) (n : Int),
    TT &&
    emp **
    ((charArray2.mixed_full p n m rows))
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
    ((charArray2.undef_full p n m)))
    )

noncomputable def array2_ext_strategy33 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (p : Int) (m : Int) (rows : (List (List Int))) (n : Int),
    TT &&
    emp **
    ((charArray2.full p n m rows))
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
    ((charArray2.undef_full p n m)))
    )

noncomputable def array2_ext_strategy7 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (rows : (List (List (@Option Int)))) (m : Int) (p : Int) (row : (List (@Option Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((intArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((intArray.mixed_full (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) m row))
    |--
    (
    TT &&
    emp **
    ((intArray2.mixed_full p n m ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  i row rows)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def array2_ext_strategy8 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (w : Int) (m : Int) (n : Int) (i : Int) (rows : (List (List (@Option Int)))) (p : Int) (row : (List (@Option Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ (w = m) ”) &&
    emp **
    ((intArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((intArray.mixed_full (p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_int) * w)) m row))
    |--
    (
    TT &&
    emp **
    ((intArray2.mixed_full p n m ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  i row rows)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def array2_ext_strategy9 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (rows : (List (List (@Option Int)))) (m : Int) (p : Int) (row : (List (@Option Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((intArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((intArray.mixed_full (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) m row))
    |--
    (
    TT &&
    emp **
    ((intArray2.mixed_full p n m ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  i row rows)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def array2_ext_strategy25 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (rows : (List (List (@Option Int)))) (m : Int) (p : Int) (row : (List (@Option Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((charArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((charArray.mixed_full (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) m row))
    |--
    (
    TT &&
    emp **
    ((charArray2.mixed_full p n m ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  i row rows)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def array2_ext_strategy26 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (w : Int) (m : Int) (n : Int) (i : Int) (rows : (List (List (@Option Int)))) (p : Int) (row : (List (@Option Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ (w = m) ”) &&
    emp **
    ((charArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((charArray.mixed_full (p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_char) * w)) m row))
    |--
    (
    TT &&
    emp **
    ((charArray2.mixed_full p n m ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  i row rows)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def array2_ext_strategy27 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (rows : (List (List (@Option Int)))) (m : Int) (p : Int) (row : (List (@Option Int))),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((charArray2.mixed_missing_i p i (0 : Int) n m rows)) **
    ((charArray.mixed_full (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) m row))
    |--
    (
    TT &&
    emp **
    ((charArray2.mixed_full p n m ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  i row rows)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def array2_ext_strategy10 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (j : Int) (m : Int) (i : Int) (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    emp **
    ((intArray2.undef_full p n m))
    |--
    (
    TT &&
    emp **
    ((intArray2.undef_missing_i p i (0 : Int) n m)) **
    ((intArray.undef_full (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) m))
    ) ** (
(
    TT &&
    emp **
    ((((p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |->_))) -* (
    TT &&
    emp **
    ((((p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |->_)))
    )

noncomputable def array2_ext_strategy11 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (j : Int) (m : Int) (i : Int) (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    emp **
    ((intArray2.undef_full p n m))
    |--
    (
    TT &&
    emp **
    ((intArray2.undef_missing_i p i (0 : Int) n m)) **
    ((intArray.undef_full (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) m))
    ) ** (
(
    TT &&
    emp **
    (((p + ((i * m) + j) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |->_))) -* (
    TT &&
    emp **
    (((p + ((i * m) + j) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |->_)))
    )

noncomputable def array2_ext_strategy12 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (w : Int) (m : Int) (n : Int) (i : Int) (j : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    (“ (w = m) ”) &&
    emp **
    ((intArray2.undef_full p n m))
    |--
    (
    TT &&
    emp **
    ((intArray2.undef_missing_i p i (0 : Int) n m)) **
    ((intArray.undef_full (p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_int) * w)) m))
    ) ** (
(
    TT &&
    emp **
    ((((p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_int) * w)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |->_))) -* (
    TT &&
    emp **
    ((((p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_int) * w)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_int)) # INT |->_)))
    )

noncomputable def array2_ext_strategy28 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (j : Int) (m : Int) (i : Int) (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    emp **
    ((charArray2.undef_full p n m))
    |--
    (
    TT &&
    emp **
    ((charArray2.undef_missing_i p i (0 : Int) n m)) **
    ((charArray.undef_full (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) m))
    ) ** (
(
    TT &&
    emp **
    ((((p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) # CHAR |->_))) -* (
    TT &&
    emp **
    ((((p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) # CHAR |->_)))
    )

noncomputable def array2_ext_strategy29 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (j : Int) (m : Int) (i : Int) (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    emp **
    ((charArray2.undef_full p n m))
    |--
    (
    TT &&
    emp **
    ((charArray2.undef_missing_i p i (0 : Int) n m)) **
    ((charArray.undef_full (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) m))
    ) ** (
(
    TT &&
    emp **
    (((p + ((i * m) + j) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) # CHAR |->_))) -* (
    TT &&
    emp **
    (((p + ((i * m) + j) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) # CHAR |->_)))
    )

noncomputable def array2_ext_strategy30 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (w : Int) (m : Int) (n : Int) (i : Int) (j : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ ((0 : Int) <= j) ”) &&
    (“ (j < m) ”) &&
    (“ (w = m) ”) &&
    emp **
    ((charArray2.undef_full p n m))
    |--
    (
    TT &&
    emp **
    ((charArray2.undef_missing_i p i (0 : Int) n m)) **
    ((charArray.undef_full (p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_char) * w)) m))
    ) ** (
(
    TT &&
    emp **
    ((((p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_char) * w)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) # CHAR |->_))) -* (
    TT &&
    emp **
    ((((p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_char) * w)) + j * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) # CHAR |->_)))
    )

noncomputable def array2_ext_strategy16 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (rows : (List (List Int))) (m : Int) (p : Int) (row : (List Int)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((charArray2.missing_i p i (0 : Int) n m rows)) **
    ((charArray.full (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) m row))
    |--
    (
    TT &&
    emp **
    ((charArray2.full p n m ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_row  i row rows)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def array2_ext_strategy17 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (w : Int) (m : Int) (n : Int) (i : Int) (rows : (List (List Int))) (p : Int) (row : (List Int)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    (“ (w = m) ”) &&
    emp **
    ((charArray2.missing_i p i (0 : Int) n m rows)) **
    ((charArray.full (p + i * ((SimpleC.SL.CNotation.sizeof_front_end_type FET_char) * w)) m row))
    |--
    (
    TT &&
    emp **
    ((charArray2.full p n m ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_row  i row rows)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def array2_ext_strategy18 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 4 };
    forall (i : Int) (n : Int) (rows : (List (List Int))) (m : Int) (p : Int) (row : (List Int)),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((charArray2.missing_i p i (0 : Int) n m rows)) **
    ((charArray.full (p + (i * m) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_char)) m row))
    |--
    (
    TT &&
    emp **
    ((charArray2.full p n m ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_row  i row rows)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

structure array2_ext_Strategy_Correct [programVariables : CEnv] : Type where
  array2_ext_strategy1_correctness : array2_ext_strategy1 (programVariables := programVariables)
  array2_ext_strategy2_correctness : array2_ext_strategy2 (programVariables := programVariables)
  array2_ext_strategy3_correctness : array2_ext_strategy3 (programVariables := programVariables)
  array2_ext_strategy4_correctness : array2_ext_strategy4 (programVariables := programVariables)
  array2_ext_strategy5_correctness : array2_ext_strategy5 (programVariables := programVariables)
  array2_ext_strategy6_correctness : array2_ext_strategy6 (programVariables := programVariables)
  array2_ext_strategy13_correctness : array2_ext_strategy13 (programVariables := programVariables)
  array2_ext_strategy14_correctness : array2_ext_strategy14 (programVariables := programVariables)
  array2_ext_strategy15_correctness : array2_ext_strategy15 (programVariables := programVariables)
  array2_ext_strategy19_correctness : array2_ext_strategy19 (programVariables := programVariables)
  array2_ext_strategy20_correctness : array2_ext_strategy20 (programVariables := programVariables)
  array2_ext_strategy21_correctness : array2_ext_strategy21 (programVariables := programVariables)
  array2_ext_strategy22_correctness : array2_ext_strategy22 (programVariables := programVariables)
  array2_ext_strategy23_correctness : array2_ext_strategy23 (programVariables := programVariables)
  array2_ext_strategy24_correctness : array2_ext_strategy24 (programVariables := programVariables)
  array2_ext_strategy31_correctness : array2_ext_strategy31 (programVariables := programVariables)
  array2_ext_strategy32_correctness : array2_ext_strategy32 (programVariables := programVariables)
  array2_ext_strategy33_correctness : array2_ext_strategy33 (programVariables := programVariables)
  array2_ext_strategy7_correctness : array2_ext_strategy7 (programVariables := programVariables)
  array2_ext_strategy8_correctness : array2_ext_strategy8 (programVariables := programVariables)
  array2_ext_strategy9_correctness : array2_ext_strategy9 (programVariables := programVariables)
  array2_ext_strategy25_correctness : array2_ext_strategy25 (programVariables := programVariables)
  array2_ext_strategy26_correctness : array2_ext_strategy26 (programVariables := programVariables)
  array2_ext_strategy27_correctness : array2_ext_strategy27 (programVariables := programVariables)
  array2_ext_strategy10_correctness : array2_ext_strategy10 (programVariables := programVariables)
  array2_ext_strategy11_correctness : array2_ext_strategy11 (programVariables := programVariables)
  array2_ext_strategy12_correctness : array2_ext_strategy12 (programVariables := programVariables)
  array2_ext_strategy28_correctness : array2_ext_strategy28 (programVariables := programVariables)
  array2_ext_strategy29_correctness : array2_ext_strategy29 (programVariables := programVariables)
  array2_ext_strategy30_correctness : array2_ext_strategy30 (programVariables := programVariables)
  array2_ext_strategy16_correctness : array2_ext_strategy16 (programVariables := programVariables)
  array2_ext_strategy17_correctness : array2_ext_strategy17 (programVariables := programVariables)
  array2_ext_strategy18_correctness : array2_ext_strategy18 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal
