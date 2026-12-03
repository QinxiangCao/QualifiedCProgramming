import SimpleC.SL.LeanPrinterPrelude

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.Verification.BuiltIn.string_literal_strategy_goal

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC


local instance string_literalStrategyGoalSacContext : SacContext := { CRules := naive_C_Rules }

private noncomputable abbrev charArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray
private noncomputable abbrev charArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray2
private noncomputable abbrev charArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray3
private noncomputable abbrev charPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharPtrArray2
private noncomputable abbrev ucharArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray
private noncomputable abbrev ucharArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray2
private noncomputable abbrev ucharArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray3
private noncomputable abbrev ucharPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharPtrArray2
private noncomputable abbrev shortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray
private noncomputable abbrev shortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray2
private noncomputable abbrev shortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray3
private noncomputable abbrev shortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortPtrArray2
private noncomputable abbrev ushortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray
private noncomputable abbrev ushortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray2
private noncomputable abbrev ushortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray3
private noncomputable abbrev ushortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortPtrArray2
private noncomputable abbrev intArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray
private noncomputable abbrev intArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray2
private noncomputable abbrev intArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray3
private noncomputable abbrev intPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntPtrArray2
private noncomputable abbrev uintArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray
private noncomputable abbrev uintArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray2
private noncomputable abbrev uintArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray3
private noncomputable abbrev uintPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntPtrArray2
private noncomputable abbrev int64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array
private noncomputable abbrev int64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array2
private noncomputable abbrev int64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array3
private noncomputable abbrev int64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64PtrArray2
private noncomputable abbrev uint64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array
private noncomputable abbrev uint64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array2
private noncomputable abbrev uint64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array3
private noncomputable abbrev uint64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64PtrArray2
private noncomputable abbrev boolArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray
private noncomputable abbrev boolArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray2
private noncomputable abbrev boolArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray3
private noncomputable abbrev int128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array
private noncomputable abbrev int128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array2
private noncomputable abbrev int128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array3
private noncomputable abbrev uint128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array
private noncomputable abbrev uint128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array2
private noncomputable abbrev uint128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array3
private noncomputable abbrev floatArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray
private noncomputable abbrev floatArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray2
private noncomputable abbrev floatArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray3
private noncomputable abbrev doubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray
private noncomputable abbrev doubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray2
private noncomputable abbrev doubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray3
private noncomputable abbrev longDoubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray
private noncomputable abbrev longDoubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray3
private noncomputable abbrev ptrArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray
private noncomputable abbrev ptrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray2
private noncomputable abbrev ptrArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray3
private noncomputable abbrev ptrPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrPtrArray2
private noncomputable abbrev store_string := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_string

private noncomputable abbrev store_stringLit := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_stringLit


noncomputable def string_literal_strategy1 : Prop :=
  forall (addr : Int) (s : SimpleC.SL.StringLib.CoqString) (LitMap : (SimpleC.SL.StringLib.CoqString -> Int)),
    TT &&
    (“ (addr = (LitMap s)) ”) &&
    emp **
    ((naive_C_Rules.GlobalStrings LitMap))
    |--
    (
    TT &&
    emp **
    ((naive_C_Rules.GlobalStrings_missing LitMap (@List.cons SimpleC.SL.StringLib.CoqString s (@List.nil SimpleC.SL.StringLib.CoqString))))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((store_stringLit addr s)))
    )

noncomputable def string_literal_strategy3 : Prop :=
  forall (addr : Int) (s : SimpleC.SL.StringLib.CoqString) (LitMap : (SimpleC.SL.StringLib.CoqString -> Int)) (l : (@List SimpleC.SL.StringLib.CoqString)),
    TT &&
    (“ (StringNotIn s l) ”) &&
    (“ (addr = (LitMap s)) ”) &&
    emp **
    ((naive_C_Rules.GlobalStrings_missing LitMap l))
    |--
    (
    TT &&
    (“ (StringNotIn s l) ”) &&
    emp **
    ((naive_C_Rules.GlobalStrings_missing LitMap (@List.cons SimpleC.SL.StringLib.CoqString s l)))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((store_stringLit addr s)))
    )

noncomputable def string_literal_strategy5 : Prop :=
  forall (i : Int) (s : SimpleC.SL.StringLib.CoqString) (addr : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < ((SimpleC.SL.StringLib.StringLibSig.StringLength s) + (1 : Int))) ”) &&
    emp **
    ((store_stringLit addr s))
    |--
    (
    TT &&
    (“ (SimpleC.SL.StringLib.StringLibSig.valid_stringLit s) ”) &&
    emp **
    ((charArray.full addr ((SimpleC.SL.StringLib.StringLibSig.StringLength s) + (1 : Int)) (SimpleC.SL.StringLib.StringLibSig.StringToList s ((SimpleC.SL.StringLib.StringLibSig.StringLength s) + (1 : Int)))))
    ) ** (
    ALL v : Int, 
(
      TT &&
      emp **
      (((addr + i * (CNotationContext.sizeof_front_end_type FET_char)) # CHAR |-> (v)))) -* (
      TT &&
      emp **
      (((addr + i * (CNotationContext.sizeof_front_end_type FET_char)) # CHAR |-> (v))))
      )

noncomputable def string_literal_strategy6 : Prop :=
  forall (addr : Int) (s1 : SimpleC.SL.StringLib.CoqString),
    TT &&
    emp **
    ((store_stringLit addr s1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL s2 : SimpleC.SL.StringLib.CoqString, 
(
      TT &&
      (“ (s1 = s2) ”) &&
      emp) -* (
      TT &&
      emp **
      ((store_stringLit addr s2)))
      )

noncomputable def string_literal_strategy7 : Prop :=
  forall (addr : Int) (s : SimpleC.SL.StringLib.CoqString) (LitMap : (SimpleC.SL.StringLib.CoqString -> Int)),
    TT &&
    (“ (addr = (LitMap s)) ”) &&
    emp **
    ((naive_C_Rules.GlobalStrings LitMap)) **
    ((store_stringLit addr s))
    |--
    (
    TT &&
    emp **
    ((store_stringLit addr s)) **
    ((naive_C_Rules.GlobalStrings_missing LitMap (@List.cons SimpleC.SL.StringLib.CoqString s (@List.nil SimpleC.SL.StringLib.CoqString))))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def string_literal_strategy8 : Prop :=
  forall (i : Int) (zs : (@List Int)) (addr : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < ((SimpleC.SL.StringLib.StringLibSig.string_length zs) + (1 : Int))) ”) &&
    emp **
    ((store_string addr zs))
    |--
    (
    TT &&
    (“ (SimpleC.SL.StringLib.StringLibSig.valid_string zs) ”) &&
    emp **
    ((charArray.full addr ((SimpleC.SL.StringLib.StringLibSig.string_length zs) + (1 : Int)) (SimpleC.SL.StringLib.StringLibSig.c_string zs)))
    ) ** (
    ALL v : Int, 
(
      TT &&
      emp **
      (((addr + i * (CNotationContext.sizeof_front_end_type FET_char)) # CHAR |-> (v)))) -* (
      TT &&
      emp **
      (((addr + i * (CNotationContext.sizeof_front_end_type FET_char)) # CHAR |-> (v))))
      )

noncomputable def string_literal_strategy9 : Prop :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL s : SimpleC.SL.StringLib.CoqString, 
(
    TT &&
    emp) -* (
    TT &&
    (“ (StringNotIn s (@List.nil SimpleC.SL.StringLib.CoqString)) ”) &&
    emp)
    )

noncomputable def string_literal_strategy10 : Prop :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL tail : (@List SimpleC.SL.StringLib.CoqString), ALL s : SimpleC.SL.StringLib.CoqString, ALL head : SimpleC.SL.StringLib.CoqString, 
(
    TT &&
    (“ (Not (s = head)) ”) &&
    (“ (StringNotIn s tail) ”) &&
    emp) -* (
    TT &&
    (“ (StringNotIn s (@List.cons SimpleC.SL.StringLib.CoqString head tail)) ”) &&
    emp)
    )

noncomputable def string_literal_strategy17 : Prop :=
  forall (addr : Int) (zs1 : (@List Int)),
    TT &&
    emp **
    ((store_string addr zs1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL zs2 : (@List Int), 
(
      TT &&
      (“ (zs1 = zs2) ”) &&
      emp) -* (
      TT &&
      emp **
      ((store_string addr zs2)))
      )

noncomputable def string_literal_strategy2 : Prop :=
  forall (LitMap : (SimpleC.SL.StringLib.CoqString -> Int)) (s : SimpleC.SL.StringLib.CoqString),
    TT &&
    emp **
    ((naive_C_Rules.GlobalStrings_missing LitMap (@List.cons SimpleC.SL.StringLib.CoqString s (@List.nil SimpleC.SL.StringLib.CoqString)))) **
    ((store_stringLit (LitMap s) s))
    |--
    (
    TT &&
    emp **
    ((naive_C_Rules.GlobalStrings LitMap))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def string_literal_strategy12 : Prop :=
  forall (s : SimpleC.SL.StringLib.CoqString),
    TT &&
    (“ (StringLookup s (@List.nil SimpleC.SL.StringLib.CoqString)) ”) &&
    emp
    |--
    (
    TT &&
    (“ (StringNotIn s (@List.nil SimpleC.SL.StringLib.CoqString)) ”) &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def string_literal_strategy13 : Prop :=
  forall (s : SimpleC.SL.StringLib.CoqString) (head : SimpleC.SL.StringLib.CoqString) (tail : (@List SimpleC.SL.StringLib.CoqString)),
    TT &&
    (“ (StringLookup s (@List.cons SimpleC.SL.StringLib.CoqString head tail)) ”) &&
    (“ (Not (s = head)) ”) &&
    emp
    |--
    (
    TT &&
    (“ (StringLookup s (@List.cons SimpleC.SL.StringLib.CoqString head tail)) ”) &&
    (“ (StringLookup s tail) ”) &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def string_literal_strategy14 : Prop :=
  forall (s : SimpleC.SL.StringLib.CoqString) (head : SimpleC.SL.StringLib.CoqString) (tail : (@List SimpleC.SL.StringLib.CoqString)),
    TT &&
    (“ (StringLookup s (@List.cons SimpleC.SL.StringLib.CoqString head tail)) ”) &&
    (“ (StringNotIn s tail) ”) &&
    (“ (Not (s = head)) ”) &&
    emp
    |--
    (
    TT &&
    (“ (StringNotIn s tail) ”) &&
    (“ (StringNotIn s (@List.cons SimpleC.SL.StringLib.CoqString head tail)) ”) &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def string_literal_strategy4 : Prop :=
  forall (l : (@List SimpleC.SL.StringLib.CoqString)) (LitMap : (SimpleC.SL.StringLib.CoqString -> Int)) (s : SimpleC.SL.StringLib.CoqString),
    TT &&
    emp **
    ((naive_C_Rules.GlobalStrings_missing LitMap (@List.cons SimpleC.SL.StringLib.CoqString s l))) **
    ((store_stringLit (LitMap s) s))
    |--
    (
    TT &&
    emp **
    ((naive_C_Rules.GlobalStrings_missing LitMap l))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def string_literal_strategy11 : Prop :=
  forall (xs : (@List SimpleC.SL.StringLib.CoqString)) (s : SimpleC.SL.StringLib.CoqString) (map : (SimpleC.SL.StringLib.CoqString -> Int)),
    TT &&
    emp **
    ((naive_C_Rules.GlobalStrings_missing map xs))
    |--
    (
    TT &&
    (“ (StringLookup s xs) ”) &&
    emp **
    ((naive_C_Rules.GlobalStrings_missing map xs))
    ) ** (
    ALL addr : Int, 
(
      TT &&
      emp **
      ((store_stringLit addr s))) -* (
      TT &&
      emp **
      ((store_stringLit addr s)))
      )

noncomputable def string_literal_strategy15 : Prop :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL s : SimpleC.SL.StringLib.CoqString, ALL addr : Int, 
(
    TT &&
    (“ (SimpleC.SL.StringLib.StringLibSig.valid_stringLit s) ”) &&
    emp **
    ((charArray.full addr ((SimpleC.SL.StringLib.StringLibSig.StringLength s) + (1 : Int)) (SimpleC.SL.StringLib.StringLibSig.StringToList s ((SimpleC.SL.StringLib.StringLibSig.StringLength s) + (1 : Int)))))) -* (
    TT &&
    emp **
    ((store_stringLit addr s)))
    )

noncomputable def string_literal_strategy16 : Prop :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL zs : (@List Int), ALL addr : Int, 
(
    TT &&
    (“ (SimpleC.SL.StringLib.StringLibSig.valid_string zs) ”) &&
    emp **
    ((charArray.full addr ((SimpleC.SL.StringLib.StringLibSig.string_length zs) + (1 : Int)) (SimpleC.SL.StringLib.StringLibSig.c_string zs)))) -* (
    TT &&
    emp **
    ((store_string addr zs)))
    )

structure string_literal_Strategy_Correct : Type where
  string_literal_strategy1_correctness : string_literal_strategy1
  string_literal_strategy3_correctness : string_literal_strategy3
  string_literal_strategy5_correctness : string_literal_strategy5
  string_literal_strategy6_correctness : string_literal_strategy6
  string_literal_strategy7_correctness : string_literal_strategy7
  string_literal_strategy8_correctness : string_literal_strategy8
  string_literal_strategy9_correctness : string_literal_strategy9
  string_literal_strategy10_correctness : string_literal_strategy10
  string_literal_strategy17_correctness : string_literal_strategy17
  string_literal_strategy2_correctness : string_literal_strategy2
  string_literal_strategy12_correctness : string_literal_strategy12
  string_literal_strategy13_correctness : string_literal_strategy13
  string_literal_strategy14_correctness : string_literal_strategy14
  string_literal_strategy4_correctness : string_literal_strategy4
  string_literal_strategy11_correctness : string_literal_strategy11
  string_literal_strategy15_correctness : string_literal_strategy15
  string_literal_strategy16_correctness : string_literal_strategy16

end SimpleC.Verification.BuiltIn.string_literal_strategy_goal
