import SimpleC.SL.LeanPrinterPrelude

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_goal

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

local instance strstr_rel_cleanup_strategy_goalSacContext : SacContext := ⟨naive_C_Rules64⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch64⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private abbrev generatedRules : AggregateRules :=
  { toSeparationLogicSig := SacContext.rules,
    Arch := SacContext.arch, Endian := SacContext.endian }

private noncomputable abbrev generatedStoreString := generatedRules.store_string
private noncomputable abbrev generatedStoreStringLit := generatedRules.store_stringLit
private noncomputable abbrev charArray := naive_C_Rules64.CharArray
private noncomputable abbrev charArray2 := naive_C_Rules64.CharArray2
private noncomputable abbrev charArray3 := naive_C_Rules64.CharArray3
private noncomputable abbrev charPtrArray2 := naive_C_Rules64.CharPtrArray2
private noncomputable abbrev ucharArray := naive_C_Rules64.UCharArray
private noncomputable abbrev ucharArray2 := naive_C_Rules64.UCharArray2
private noncomputable abbrev ucharArray3 := naive_C_Rules64.UCharArray3
private noncomputable abbrev ucharPtrArray2 := naive_C_Rules64.UCharPtrArray2
private noncomputable abbrev shortArray := naive_C_Rules64.ShortArray
private noncomputable abbrev shortArray2 := naive_C_Rules64.ShortArray2
private noncomputable abbrev shortArray3 := naive_C_Rules64.ShortArray3
private noncomputable abbrev shortPtrArray2 := naive_C_Rules64.ShortPtrArray2
private noncomputable abbrev ushortArray := naive_C_Rules64.UShortArray
private noncomputable abbrev ushortArray2 := naive_C_Rules64.UShortArray2
private noncomputable abbrev ushortArray3 := naive_C_Rules64.UShortArray3
private noncomputable abbrev ushortPtrArray2 := naive_C_Rules64.UShortPtrArray2
private noncomputable abbrev intArray := naive_C_Rules64.IntArray
private noncomputable abbrev intArray2 := naive_C_Rules64.IntArray2
private noncomputable abbrev intArray3 := naive_C_Rules64.IntArray3
private noncomputable abbrev intPtrArray2 := naive_C_Rules64.IntPtrArray2
private noncomputable abbrev uintArray := naive_C_Rules64.UIntArray
private noncomputable abbrev uintArray2 := naive_C_Rules64.UIntArray2
private noncomputable abbrev uintArray3 := naive_C_Rules64.UIntArray3
private noncomputable abbrev uintPtrArray2 := naive_C_Rules64.UIntPtrArray2
private noncomputable abbrev int64Array := naive_C_Rules64.Int64Array
private noncomputable abbrev int64Array2 := naive_C_Rules64.Int64Array2
private noncomputable abbrev int64Array3 := naive_C_Rules64.Int64Array3
private noncomputable abbrev int64PtrArray2 := naive_C_Rules64.Int64PtrArray2
private noncomputable abbrev uint64Array := naive_C_Rules64.UInt64Array
private noncomputable abbrev uint64Array2 := naive_C_Rules64.UInt64Array2
private noncomputable abbrev uint64Array3 := naive_C_Rules64.UInt64Array3
private noncomputable abbrev uint64PtrArray2 := naive_C_Rules64.UInt64PtrArray2
private noncomputable abbrev boolArray := naive_C_Rules64.BoolArray
private noncomputable abbrev boolArray2 := naive_C_Rules64.BoolArray2
private noncomputable abbrev boolArray3 := naive_C_Rules64.BoolArray3
private noncomputable abbrev int128Array := naive_C_Rules64.Int128Array
private noncomputable abbrev int128Array2 := naive_C_Rules64.Int128Array2
private noncomputable abbrev int128Array3 := naive_C_Rules64.Int128Array3
private noncomputable abbrev uint128Array := naive_C_Rules64.UInt128Array
private noncomputable abbrev uint128Array2 := naive_C_Rules64.UInt128Array2
private noncomputable abbrev uint128Array3 := naive_C_Rules64.UInt128Array3
private noncomputable abbrev floatArray := naive_C_Rules64.FloatArray
private noncomputable abbrev floatArray2 := naive_C_Rules64.FloatArray2
private noncomputable abbrev floatArray3 := naive_C_Rules64.FloatArray3
private noncomputable abbrev doubleArray := naive_C_Rules64.DoubleArray
private noncomputable abbrev doubleArray2 := naive_C_Rules64.DoubleArray2
private noncomputable abbrev doubleArray3 := naive_C_Rules64.DoubleArray3
private noncomputable abbrev longDoubleArray := naive_C_Rules64.LongDoubleArray
private noncomputable abbrev longDoubleArray2 := naive_C_Rules64.LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := naive_C_Rules64.LongDoubleArray3
private noncomputable abbrev ptrArray := naive_C_Rules64.PtrArray
private noncomputable abbrev ptrArray2 := naive_C_Rules64.PtrArray2
private noncomputable abbrev ptrArray3 := naive_C_Rules64.PtrArray3
private noncomputable abbrev ptrPtrArray2 := naive_C_Rules64.PtrPtrArray2
private noncomputable abbrev store_string := naive_C_Rules64.store_string

private noncomputable abbrev store_stringLit := naive_C_Rules64.store_stringLit


noncomputable def strstr_rel_cleanup_strategy1 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 8 };
    forall (p : Int) (l : (List (@Option Int))) (n : Int),
    TT &&
    emp **
    ((uint64Array.mixed_full p n l))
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
    ((uint64Array.undef_full p n)))
    )

noncomputable def strstr_rel_cleanup_strategy2 [programVariables : CEnv] : Prop :=
  letI : CEnv := { programVariables with cenv_ptr_size := 8 };
    forall (n : Int) (v : Int) (p : Int),
    TT &&
    (“ ((1 : Int) <= n) ”) &&
    emp **
    (((p + (0 : Int) * (SimpleC.SL.CNotation.sizeof_front_end_type FET_uint64)) # UINT64 |-> (v))) **
    ((uint64Array.undef_seg p (1 : Int) n))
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
    ((uint64Array.undef_full p n)))
    )

structure strstr_rel_cleanup_Strategy_Correct [programVariables : CEnv] : Type where
  strstr_rel_cleanup_strategy1_correctness : strstr_rel_cleanup_strategy1 (programVariables := programVariables)
  strstr_rel_cleanup_strategy2_correctness : strstr_rel_cleanup_strategy2 (programVariables := programVariables)

end SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_goal
