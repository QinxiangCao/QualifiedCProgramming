import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.kings_game.kings_game_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.kings_game.kings_game_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.kings_game.kings_game_lib
open scoped SimpleC SimpleC.SL.SAC CoqZ

local instance : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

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

noncomputable def swap_ministers_safety_wit_1 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  ((( &( "tmp_left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a (2 * n) flat)
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def swap_ministers_safety_wit_2 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  ((( &( "tmp_left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a (2 * n) flat)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_ministers_safety_wit_3 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  ((( &( "tmp_right" ) )) # Int |->_)
  ** (intArray.full a (2 * n) flat)
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def swap_ministers_safety_wit_4 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  ((( &( "tmp_right" ) )) # Int |->_)
  ** (intArray.full a (2 * n) flat)
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def swap_ministers_safety_wit_5 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  ((( &( "tmp_right" ) )) # Int |->_)
  ** (intArray.full a (2 * n) flat)
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_ministers_safety_wit_6 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  ((( &( "tmp_right" ) )) # Int |->_)
  ** (intArray.full a (2 * n) flat)
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def swap_ministers_safety_wit_7 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) flat)
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def swap_ministers_safety_wit_8 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) flat)
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_ministers_safety_wit_9 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) flat)
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((2 * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * j)) ”

noncomputable def swap_ministers_safety_wit_10 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) flat)
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_ministers_safety_wit_11 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def swap_ministers_safety_wit_12 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def swap_ministers_safety_wit_13 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_ministers_safety_wit_14 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def swap_ministers_safety_wit_15 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((2 * j) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * j) + 1)) ”

noncomputable def swap_ministers_safety_wit_16 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((2 * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * j)) ”

noncomputable def swap_ministers_safety_wit_17 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_ministers_safety_wit_18 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def swap_ministers_safety_wit_19 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((2 * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * j)) ”

noncomputable def swap_ministers_safety_wit_20 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_ministers_safety_wit_21 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (((2 * j) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * j) + 1)) ”

noncomputable def swap_ministers_safety_wit_22 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((2 * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * j)) ”

noncomputable def swap_ministers_safety_wit_23 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def swap_ministers_safety_wit_24 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))
  ** ((( &( "tmp_right" ) )) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** ((( &( "tmp_left" ) )) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def swap_ministers_return_wit_1 : Prop :=
  (
forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) (((2 * j) + 1)) ((Znth ((2 * i) + 1) flat (0 : Int))) (((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))))
|--
  “ (FlatMinisters (minister_swap_flat (flat) (i) (j)) (minister_swap (ps) (i) (j))) ” &&
  “ (MinisterPermutation ps (minister_swap (ps) (i) (j))) ”
  &&  (intArray.full a (2 * n) (minister_swap_flat (flat) (i) (j)))
) ∨
(
forall (flat : (List Int)) (ps : (List minister)) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  TT && emp 
|--
  “ (MinisterPermutation ps (minister_swap (ps) (i) (j))) ” &&
  “ (FlatMinisters (minister_swap_flat (flat) (i) (j)) (minister_swap (ps) (i) (j))) ” &&
  “ (((@replace_Znth Int) (((2 * j) + 1)) ((Znth ((2 * i) + 1) flat (0 : Int))) (((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))) = (minister_swap_flat (flat) (i) (j))) ”
  &&  emp
)

noncomputable def swap_ministers_return_wit_1_split_goal_1 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (MinisterPermutation ps (minister_swap (ps) (i) (j)))

noncomputable def swap_ministers_return_wit_1_split_goal_2 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (FlatMinisters (minister_swap_flat (flat) (i) (j)) (minister_swap (ps) (i) (j)))

noncomputable def swap_ministers_return_wit_1_split_goal_3 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (((@replace_Znth Int) (((2 * j) + 1)) ((Znth ((2 * i) + 1) flat (0 : Int))) (((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))) = (minister_swap_flat (flat) (i) (j)))

noncomputable def swap_ministers_partial_solve_wit_1 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) flat)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength minister) (ps)) = n) ” &&
  “ (FlatMinisters flat ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps))) ”
  &&  (((a + ((2 * i) * sizeof(INT)))) # Int |-> ((Znth (2 * i) flat (0 : Int))))
  ** (intArray.missing_i a (2 * i) (0 : Int) (2 * n) flat)

noncomputable def swap_ministers_partial_solve_wit_2 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) flat)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength minister) (ps)) = n) ” &&
  “ (FlatMinisters flat ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps))) ”
  &&  (((a + (((2 * i) + 1) * sizeof(INT)))) # Int |-> ((Znth ((2 * i) + 1) flat (0 : Int))))
  ** (intArray.missing_i a ((2 * i) + 1) (0 : Int) (2 * n) flat)

noncomputable def swap_ministers_partial_solve_wit_3 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) flat)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength minister) (ps)) = n) ” &&
  “ (FlatMinisters flat ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps))) ”
  &&  (((a + ((2 * j) * sizeof(INT)))) # Int |-> ((Znth (2 * j) flat (0 : Int))))
  ** (intArray.missing_i a (2 * j) (0 : Int) (2 * n) flat)

noncomputable def swap_ministers_partial_solve_wit_4 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) flat)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength minister) (ps)) = n) ” &&
  “ (FlatMinisters flat ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps))) ”
  &&  (((a + ((2 * i) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a (2 * i) (0 : Int) (2 * n) flat)

noncomputable def swap_ministers_partial_solve_wit_5 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength minister) (ps)) = n) ” &&
  “ (FlatMinisters flat ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps))) ”
  &&  (((a + (((2 * j) + 1) * sizeof(INT)))) # Int |-> ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))))
  ** (intArray.missing_i a ((2 * j) + 1) (0 : Int) (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))

noncomputable def swap_ministers_partial_solve_wit_6 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength minister) (ps)) = n) ” &&
  “ (FlatMinisters flat ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps))) ”
  &&  (((a + (((2 * i) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a ((2 * i) + 1) (0 : Int) (2 * n) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))

noncomputable def swap_ministers_partial_solve_wit_7 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength minister) (ps)) = n) ” &&
  “ (FlatMinisters flat ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps))) ”
  &&  (((a + ((2 * j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a (2 * j) (0 : Int) (2 * n) ((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))

noncomputable def swap_ministers_partial_solve_wit_8 : Prop :=
  forall (flat : (List Int)) (ps : (List minister)) (a : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps)))) ,
  (intArray.full a (2 * n) ((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength minister) (ps)) = n) ” &&
  “ (FlatMinisters flat ps) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (ps))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (ps))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (ps))) ”
  &&  (((a + (((2 * j) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a ((2 * j) + 1) (0 : Int) (2 * n) ((@replace_Znth Int) ((2 * j)) ((Znth (2 * i) flat (0 : Int))) (((@replace_Znth Int) (((2 * i) + 1)) ((Znth ((2 * j) + 1) ((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)) (0 : Int))) (((@replace_Znth Int) ((2 * i)) ((Znth (2 * j) flat (0 : Int))) (flat)))))))

noncomputable def kings_game_safety_wit_1 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.undef_full ans (2 * n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def kings_game_safety_wit_2 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= k)) (PreH15 : (k <= (2 * n))) ,
  ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.seg ans (0 : Int) k ((@sublist Int) ((0 : Int)) (k) (input_flat)))
  ** (intArray.undef_seg ans k (2 * n))
|--
  “ ((2 * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * n)) ”

noncomputable def kings_game_safety_wit_3 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= k)) (PreH15 : (k <= (2 * n))) ,
  ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.seg ans (0 : Int) k ((@sublist Int) ((0 : Int)) (k) (input_flat)))
  ** (intArray.undef_seg ans k (2 * n))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def kings_game_safety_wit_4 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (k : Int) ,
forall (PreH1 : (k < (2 * n))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= k)) (PreH16 : (k <= (2 * n))) ,
  (intArray.seg ans (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (k) (input_flat)) ++ ((Znth k input_flat (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ans (k + 1) (2 * n))
  ** (intArray.full ministers (2 * n) input_flat)
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def kings_game_safety_wit_5 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (k : Int) ,
forall (PreH1 : (k < (2 * n))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= k)) (PreH16 : (k <= (2 * n))) ,
  (intArray.seg ans (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (k) (input_flat)) ++ ((Znth k input_flat (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ans (k + 1) (2 * n))
  ** (intArray.full ministers (2 * n) input_flat)
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kings_game_safety_wit_6 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (k : Int) ,
forall (PreH1 : (k >= (2 * n))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= k)) (PreH16 : (k <= (2 * n))) ,
  ((( &( "pass" ) )) # Int |->_)
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.seg ans (0 : Int) k ((@sublist Int) ((0 : Int)) (k) (input_flat)))
  ** (intArray.undef_seg ans k (2 * n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def kings_game_safety_wit_7 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((0 : Int) <= pass)) (PreH14 : (pass <= (n - 1))) (PreH15 : (((@Zlength minister) (cur)) = n)) (PreH16 : (FlatMinisters flat_cur cur)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH21 : (MinisterPermutation input cur)) (PreH22 : (BubbleOuterProperty cur n pass)) ,
  ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def kings_game_safety_wit_8 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((0 : Int) <= pass)) (PreH14 : (pass <= (n - 1))) (PreH15 : (((@Zlength minister) (cur)) = n)) (PreH16 : (FlatMinisters flat_cur cur)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH21 : (MinisterPermutation input cur)) (PreH22 : (BubbleOuterProperty cur n pass)) ,
  ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kings_game_safety_wit_9 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) ,
forall (PreH1 : (pass < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass <= (n - 1))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH22 : (MinisterPermutation input cur)) (PreH23 : (BubbleOuterProperty cur n pass)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def kings_game_safety_wit_10 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((0 : Int) <= pass)) (PreH14 : (pass < (n - 1))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= ((n - 1) - pass))) (PreH17 : (((@Zlength minister) (cur)) = n)) (PreH18 : (FlatMinisters flat_cur cur)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : (MinisterPermutation input cur)) (PreH24 : (BubbleOuterProperty cur n pass)) (PreH25 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
|--
  “ (((n - 1) - pass) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((n - 1) - pass)) ”

noncomputable def kings_game_safety_wit_11 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((0 : Int) <= pass)) (PreH14 : (pass < (n - 1))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= ((n - 1) - pass))) (PreH17 : (((@Zlength minister) (cur)) = n)) (PreH18 : (FlatMinisters flat_cur cur)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : (MinisterPermutation input cur)) (PreH24 : (BubbleOuterProperty cur n pass)) (PreH25 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def kings_game_safety_wit_12 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((0 : Int) <= pass)) (PreH14 : (pass < (n - 1))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= ((n - 1) - pass))) (PreH17 : (((@Zlength minister) (cur)) = n)) (PreH18 : (FlatMinisters flat_cur cur)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : (MinisterPermutation input cur)) (PreH24 : (BubbleOuterProperty cur n pass)) (PreH25 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kings_game_safety_wit_13 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "left1" ) )) # Int |->_)
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
|--
  “ ((2 * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * j)) ”

noncomputable def kings_game_safety_wit_14 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "left1" ) )) # Int |->_)
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def kings_game_safety_wit_15 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "right1" ) )) # Int |->_)
  ** (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (((2 * j) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * j) + 1)) ”

noncomputable def kings_game_safety_wit_16 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "right1" ) )) # Int |->_)
  ** (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ ((2 * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * j)) ”

noncomputable def kings_game_safety_wit_17 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "right1" ) )) # Int |->_)
  ** (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def kings_game_safety_wit_18 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "right1" ) )) # Int |->_)
  ** (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kings_game_safety_wit_19 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "left2" ) )) # Int |->_)
  ** (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ ((2 * (j + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * (j + 1))) ”

noncomputable def kings_game_safety_wit_20 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "left2" ) )) # Int |->_)
  ** (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def kings_game_safety_wit_21 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "left2" ) )) # Int |->_)
  ** (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def kings_game_safety_wit_22 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "left2" ) )) # Int |->_)
  ** (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kings_game_safety_wit_23 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "right2" ) )) # Int |->_)
  ** (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (((2 * (j + 1)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * (j + 1)) + 1)) ”

noncomputable def kings_game_safety_wit_24 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "right2" ) )) # Int |->_)
  ** (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ ((2 * (j + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * (j + 1))) ”

noncomputable def kings_game_safety_wit_25 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "right2" ) )) # Int |->_)
  ** (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def kings_game_safety_wit_26 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "right2" ) )) # Int |->_)
  ** (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def kings_game_safety_wit_27 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "right2" ) )) # Int |->_)
  ** (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kings_game_safety_wit_28 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "right2" ) )) # Int |->_)
  ** (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kings_game_safety_wit_29 : Prop :=
  (
forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "right2" ) )) # Int |-> ((Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int)))) ”
) ∨
(
forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "right2" ) )) # Int |-> ((Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int)))) ”
)

noncomputable def kings_game_safety_wit_29_split_goal_1 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "right2" ) )) # Int |-> ((Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))) <= INT_MAX) ”

noncomputable def kings_game_safety_wit_29_split_goal_2 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "right2" ) )) # Int |-> ((Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ ((INT_MIN) <= ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int)))) ”

noncomputable def kings_game_safety_wit_30 : Prop :=
  (
forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "right2" ) )) # Int |-> ((Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int)))) ”
) ∨
(
forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "right2" ) )) # Int |-> ((Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int)))) ”
)

noncomputable def kings_game_safety_wit_30_split_goal_1 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "right2" ) )) # Int |-> ((Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) <= INT_MAX) ”

noncomputable def kings_game_safety_wit_30_split_goal_2 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "right2" ) )) # Int |-> ((Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ ((INT_MIN) <= ((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int)))) ”

noncomputable def kings_game_safety_wit_31 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) > ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH2 : (j < ((n - 1) - pass))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= pass)) (PreH16 : (pass < (n - 1))) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= ((n - 1) - pass))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH25 : (MinisterPermutation input cur)) (PreH26 : (BubbleOuterProperty cur n pass)) (PreH27 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "right2" ) )) # Int |-> ((Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def kings_game_safety_wit_32 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) > ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH2 : (j < ((n - 1) - pass))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= pass)) (PreH16 : (pass < (n - 1))) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= ((n - 1) - pass))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH25 : (MinisterPermutation input cur)) (PreH26 : (BubbleOuterProperty cur n pass)) (PreH27 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "right2" ) )) # Int |-> ((Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))
  ** ((( &( "left2" ) )) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** ((( &( "right1" ) )) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** ((( &( "left1" ) )) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kings_game_safety_wit_33 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1))) (minister_swap (cur) (j) ((j + 1))))) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1))))) (PreH3 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) > ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH4 : (j < ((n - 1) - pass))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH17 : ((0 : Int) <= pass)) (PreH18 : (pass < (n - 1))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= ((n - 1) - pass))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH27 : (MinisterPermutation input cur)) (PreH28 : (BubbleOuterProperty cur n pass)) (PreH29 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) (minister_swap_flat (flat_cur) (j) ((j + 1))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def kings_game_safety_wit_34 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1))) (minister_swap (cur) (j) ((j + 1))))) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1))))) (PreH3 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) > ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH4 : (j < ((n - 1) - pass))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH17 : ((0 : Int) <= pass)) (PreH18 : (pass < (n - 1))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= ((n - 1) - pass))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH27 : (MinisterPermutation input cur)) (PreH28 : (BubbleOuterProperty cur n pass)) (PreH29 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) (minister_swap_flat (flat_cur) (j) ((j + 1))))
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kings_game_safety_wit_35 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) <= ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH2 : (j < ((n - 1) - pass))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= pass)) (PreH16 : (pass < (n - 1))) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= ((n - 1) - pass))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH25 : (MinisterPermutation input cur)) (PreH26 : (BubbleOuterProperty cur n pass)) (PreH27 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def kings_game_safety_wit_36 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) <= ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH2 : (j < ((n - 1) - pass))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= pass)) (PreH16 : (pass < (n - 1))) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= ((n - 1) - pass))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH25 : (MinisterPermutation input cur)) (PreH26 : (BubbleOuterProperty cur n pass)) (PreH27 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kings_game_safety_wit_37 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
|--
  “ ((pass + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pass + 1)) ”

noncomputable def kings_game_safety_wit_38 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  ((( &( "ministers" ) )) # Ptr |-> (ministers))
  ** ((( &( "ans" ) )) # Ptr |-> (ans))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "king_left" ) )) # Int |-> (king_left))
  ** ((( &( "king_right" ) )) # Int |-> (king_right))
  ** ((( &( "pass" ) )) # Int |-> (pass))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def kings_game_entail_wit_1 : Prop :=
  (
forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) ,
  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.undef_full ans (2 * n))
|--
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (1 <= king_left) ” &&
  “ (king_left <= 10) ” &&
  “ (1 <= king_right) ” &&
  “ (king_right <= 10) ” &&
  “ (((@Zlength minister) (input)) = n) ” &&
  “ (((@Zlength Int) (input_flat)) = (2 * n)) ” &&
  “ (FlatMinisters input_flat input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (2 * n)) ”
  &&  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.seg ans (0 : Int) (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (input_flat)))
  ** (intArray.undef_seg ans (0 : Int) (2 * n))
) ∨
(
forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) ,
  TT && emp 
|--
  “ (((@Zlength Int) (input_flat)) = (2 * n)) ” &&
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (input_flat)) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def kings_game_entail_wit_1_split_goal_1 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) ,
  (((@Zlength Int) (input_flat)) = (2 * n))

noncomputable def kings_game_entail_wit_1_split_goal_2 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) ,
  (((@sublist Int) ((0 : Int)) ((0 : Int)) (input_flat)) = (@List.nil Int))

noncomputable def kings_game_entail_wit_2 : Prop :=
  (
forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (k : Int) ,
forall (PreH1 : (k < (2 * n))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= k)) (PreH16 : (k <= (2 * n))) ,
  (intArray.seg ans (0 : Int) (k + 1) (((@sublist Int) ((0 : Int)) (k) (input_flat)) ++ ((Znth k input_flat (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ans (k + 1) (2 * n))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (1 <= king_left) ” &&
  “ (king_left <= 10) ” &&
  “ (1 <= king_right) ” &&
  “ (king_right <= 10) ” &&
  “ (((@Zlength minister) (input)) = n) ” &&
  “ (((@Zlength Int) (input_flat)) = (2 * n)) ” &&
  “ (FlatMinisters input_flat input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= (2 * n)) ”
  &&  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.seg ans (0 : Int) (k + 1) ((@sublist Int) ((0 : Int)) ((k + 1)) (input_flat)))
  ** (intArray.undef_seg ans (k + 1) (2 * n))
) ∨
(
forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (k : Int) ,
forall (PreH1 : (k < (2 * n))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= k)) (PreH16 : (k <= (2 * n))) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (k) (input_flat)) ++ ((Znth k input_flat (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((k + 1)) (input_flat))) ”
  &&  emp
)

noncomputable def kings_game_entail_wit_2_split_goal_1 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (k : Int) ,
forall (PreH1 : (k < (2 * n))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= k)) (PreH16 : (k <= (2 * n))) ,
  ((((@sublist Int) ((0 : Int)) (k) (input_flat)) ++ ((Znth k input_flat (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((k + 1)) (input_flat)))

noncomputable def kings_game_entail_wit_3 : Prop :=
  (
forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (k : Int) ,
forall (PreH1 : (k >= (2 * n))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= k)) (PreH16 : (k <= (2 * n))) ,
  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.seg ans (0 : Int) k ((@sublist Int) ((0 : Int)) (k) (input_flat)))
  ** (intArray.undef_seg ans k (2 * n))
|--
  EX flat_cur : (List Int), EX cur : (List minister),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (1 <= king_left) ” &&
  “ (king_left <= 10) ” &&
  “ (1 <= king_right) ” &&
  “ (king_right <= 10) ” &&
  “ (((@Zlength minister) (input)) = n) ” &&
  “ (FlatMinisters input_flat input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ (((@Zlength minister) (cur)) = n) ” &&
  “ (FlatMinisters flat_cur cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur))) ” &&
  “ (MinisterPermutation input cur) ” &&
  “ (BubbleOuterProperty cur n (0 : Int)) ”
  &&  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
) ∨
(
forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (k : Int) ,
forall (PreH1 : (k >= (2 * n))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= k)) (PreH16 : (k <= (2 * n))) ,
  TT && emp 
|--
  “ (BubbleOuterProperty input n (0 : Int)) ” &&
  “ (MinisterPermutation input input) ” &&
  “ (FlatMinisters ((@sublist Int) ((0 : Int)) (k) (input_flat)) input) ”
  &&  emp
)

noncomputable def kings_game_entail_wit_3_split_goal_1 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (k : Int) ,
forall (PreH1 : (k >= (2 * n))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= k)) (PreH16 : (k <= (2 * n))) ,
  (BubbleOuterProperty input n (0 : Int))

noncomputable def kings_game_entail_wit_3_split_goal_2 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (k : Int) ,
forall (PreH1 : (k >= (2 * n))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= k)) (PreH16 : (k <= (2 * n))) ,
  (MinisterPermutation input input)

noncomputable def kings_game_entail_wit_3_split_goal_3 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (k : Int) ,
forall (PreH1 : (k >= (2 * n))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= k)) (PreH16 : (k <= (2 * n))) ,
  (FlatMinisters ((@sublist Int) ((0 : Int)) (k) (input_flat)) input)

noncomputable def kings_game_entail_wit_4 : Prop :=
  (
forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) ,
forall (PreH1 : (pass < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass <= (n - 1))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH22 : (MinisterPermutation input cur)) (PreH23 : (BubbleOuterProperty cur n pass)) ,
  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
|--
  EX flat_cur_2 : (List Int), EX cur_2 : (List minister),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (1 <= king_left) ” &&
  “ (king_left <= 10) ” &&
  “ (1 <= king_right) ” &&
  “ (king_right <= 10) ” &&
  “ (((@Zlength minister) (input)) = n) ” &&
  “ (FlatMinisters input_flat input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((0 : Int) <= pass) ” &&
  “ (pass < (n - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((n - 1) - pass)) ” &&
  “ (((@Zlength minister) (cur_2)) = n) ” &&
  “ (FlatMinisters flat_cur_2 cur_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur_2))) ” &&
  “ (MinisterPermutation input cur_2) ” &&
  “ (BubbleOuterProperty cur_2 n pass) ” &&
  “ (BubbleScanProperty cur_2 n pass (0 : Int)) ”
  &&  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur_2)
) ∨
(
forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) ,
forall (PreH1 : (pass < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass <= (n - 1))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH22 : (MinisterPermutation input cur)) (PreH23 : (BubbleOuterProperty cur n pass)) ,
  TT && emp 
|--
  “ (BubbleScanProperty input n pass (0 : Int)) ” &&
  “ (BubbleOuterProperty input n pass) ” &&
  “ (MinisterPermutation input input) ” &&
  “ (FlatMinisters flat_cur input) ”
  &&  emp
)

noncomputable def kings_game_entail_wit_4_split_goal_1 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) ,
forall (PreH1 : (pass < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass <= (n - 1))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH22 : (MinisterPermutation input cur)) (PreH23 : (BubbleOuterProperty cur n pass)) ,
  (BubbleScanProperty input n pass (0 : Int))

noncomputable def kings_game_entail_wit_4_split_goal_2 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) ,
forall (PreH1 : (pass < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass <= (n - 1))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH22 : (MinisterPermutation input cur)) (PreH23 : (BubbleOuterProperty cur n pass)) ,
  (BubbleOuterProperty input n pass)

noncomputable def kings_game_entail_wit_4_split_goal_3 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) ,
forall (PreH1 : (pass < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass <= (n - 1))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH22 : (MinisterPermutation input cur)) (PreH23 : (BubbleOuterProperty cur n pass)) ,
  (MinisterPermutation input input)

noncomputable def kings_game_entail_wit_4_split_goal_4 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) ,
forall (PreH1 : (pass < (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass <= (n - 1))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH22 : (MinisterPermutation input cur)) (PreH23 : (BubbleOuterProperty cur n pass)) ,
  (FlatMinisters flat_cur input)

noncomputable def kings_game_entail_wit_5_1 : Prop :=
  (
forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1))) (minister_swap (cur) (j) ((j + 1))))) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1))))) (PreH3 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) > ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH4 : (j < ((n - 1) - pass))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH17 : ((0 : Int) <= pass)) (PreH18 : (pass < (n - 1))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= ((n - 1) - pass))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH27 : (MinisterPermutation input cur)) (PreH28 : (BubbleOuterProperty cur n pass)) (PreH29 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) (minister_swap_flat (flat_cur) (j) ((j + 1))))
  ** (intArray.full ministers (2 * n) input_flat)
|--
  EX flat_cur_2 : (List Int), EX cur_2 : (List minister),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (1 <= king_left) ” &&
  “ (king_left <= 10) ” &&
  “ (1 <= king_right) ” &&
  “ (king_right <= 10) ” &&
  “ (((@Zlength minister) (input)) = n) ” &&
  “ (FlatMinisters input_flat input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((0 : Int) <= pass) ” &&
  “ (pass < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((n - 1) - pass)) ” &&
  “ (((@Zlength minister) (cur_2)) = n) ” &&
  “ (FlatMinisters flat_cur_2 cur_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur_2))) ” &&
  “ (MinisterPermutation input cur_2) ” &&
  “ (BubbleOuterProperty cur_2 n pass) ” &&
  “ (BubbleScanProperty cur_2 n pass (j + 1)) ”
  &&  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur_2)
) ∨
(
forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1))) (minister_swap (cur) (j) ((j + 1))))) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1))))) (PreH3 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) > ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH4 : (j < ((n - 1) - pass))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH17 : ((0 : Int) <= pass)) (PreH18 : (pass < (n - 1))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= ((n - 1) - pass))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH27 : (MinisterPermutation input cur)) (PreH28 : (BubbleOuterProperty cur n pass)) (PreH29 : (BubbleScanProperty cur n pass j)) ,
  TT && emp 
|--
  “ (BubbleScanProperty input n pass (j + 1)) ” &&
  “ (BubbleOuterProperty input n pass) ” &&
  “ (MinisterPermutation input input) ” &&
  “ (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1))) input) ”
  &&  emp
)

noncomputable def kings_game_entail_wit_5_1_split_goal_1 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1))) (minister_swap (cur) (j) ((j + 1))))) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1))))) (PreH3 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) > ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH4 : (j < ((n - 1) - pass))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH17 : ((0 : Int) <= pass)) (PreH18 : (pass < (n - 1))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= ((n - 1) - pass))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH27 : (MinisterPermutation input cur)) (PreH28 : (BubbleOuterProperty cur n pass)) (PreH29 : (BubbleScanProperty cur n pass j)) ,
  (BubbleScanProperty input n pass (j + 1))

noncomputable def kings_game_entail_wit_5_1_split_goal_2 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1))) (minister_swap (cur) (j) ((j + 1))))) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1))))) (PreH3 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) > ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH4 : (j < ((n - 1) - pass))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH17 : ((0 : Int) <= pass)) (PreH18 : (pass < (n - 1))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= ((n - 1) - pass))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH27 : (MinisterPermutation input cur)) (PreH28 : (BubbleOuterProperty cur n pass)) (PreH29 : (BubbleScanProperty cur n pass j)) ,
  (BubbleOuterProperty input n pass)

noncomputable def kings_game_entail_wit_5_1_split_goal_3 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1))) (minister_swap (cur) (j) ((j + 1))))) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1))))) (PreH3 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) > ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH4 : (j < ((n - 1) - pass))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH17 : ((0 : Int) <= pass)) (PreH18 : (pass < (n - 1))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= ((n - 1) - pass))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH27 : (MinisterPermutation input cur)) (PreH28 : (BubbleOuterProperty cur n pass)) (PreH29 : (BubbleScanProperty cur n pass j)) ,
  (MinisterPermutation input input)

noncomputable def kings_game_entail_wit_5_1_split_goal_4 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1))) (minister_swap (cur) (j) ((j + 1))))) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1))))) (PreH3 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) > ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH4 : (j < ((n - 1) - pass))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH17 : ((0 : Int) <= pass)) (PreH18 : (pass < (n - 1))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= ((n - 1) - pass))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH27 : (MinisterPermutation input cur)) (PreH28 : (BubbleOuterProperty cur n pass)) (PreH29 : (BubbleScanProperty cur n pass j)) ,
  (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1))) input)

noncomputable def kings_game_entail_wit_5_2 : Prop :=
  (
forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) <= ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH2 : (j < ((n - 1) - pass))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= pass)) (PreH16 : (pass < (n - 1))) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= ((n - 1) - pass))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH25 : (MinisterPermutation input cur)) (PreH26 : (BubbleOuterProperty cur n pass)) (PreH27 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** (intArray.full ministers (2 * n) input_flat)
|--
  EX flat_cur_2 : (List Int), EX cur_2 : (List minister),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (1 <= king_left) ” &&
  “ (king_left <= 10) ” &&
  “ (1 <= king_right) ” &&
  “ (king_right <= 10) ” &&
  “ (((@Zlength minister) (input)) = n) ” &&
  “ (FlatMinisters input_flat input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((0 : Int) <= pass) ” &&
  “ (pass < (n - 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((n - 1) - pass)) ” &&
  “ (((@Zlength minister) (cur_2)) = n) ” &&
  “ (FlatMinisters flat_cur_2 cur_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur_2))) ” &&
  “ (MinisterPermutation input cur_2) ” &&
  “ (BubbleOuterProperty cur_2 n pass) ” &&
  “ (BubbleScanProperty cur_2 n pass (j + 1)) ”
  &&  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur_2)
) ∨
(
forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) <= ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH2 : (j < ((n - 1) - pass))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= pass)) (PreH16 : (pass < (n - 1))) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= ((n - 1) - pass))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH25 : (MinisterPermutation input cur)) (PreH26 : (BubbleOuterProperty cur n pass)) (PreH27 : (BubbleScanProperty cur n pass j)) ,
  TT && emp 
|--
  “ (BubbleScanProperty input n pass (j + 1)) ” &&
  “ (BubbleOuterProperty input n pass) ” &&
  “ (MinisterPermutation input input) ” &&
  “ (FlatMinisters flat_cur input) ”
  &&  emp
)

noncomputable def kings_game_entail_wit_5_2_split_goal_1 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) <= ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH2 : (j < ((n - 1) - pass))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= pass)) (PreH16 : (pass < (n - 1))) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= ((n - 1) - pass))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH25 : (MinisterPermutation input cur)) (PreH26 : (BubbleOuterProperty cur n pass)) (PreH27 : (BubbleScanProperty cur n pass j)) ,
  (BubbleScanProperty input n pass (j + 1))

noncomputable def kings_game_entail_wit_5_2_split_goal_2 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) <= ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH2 : (j < ((n - 1) - pass))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= pass)) (PreH16 : (pass < (n - 1))) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= ((n - 1) - pass))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH25 : (MinisterPermutation input cur)) (PreH26 : (BubbleOuterProperty cur n pass)) (PreH27 : (BubbleScanProperty cur n pass j)) ,
  (BubbleOuterProperty input n pass)

noncomputable def kings_game_entail_wit_5_2_split_goal_3 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) <= ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH2 : (j < ((n - 1) - pass))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= pass)) (PreH16 : (pass < (n - 1))) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= ((n - 1) - pass))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH25 : (MinisterPermutation input cur)) (PreH26 : (BubbleOuterProperty cur n pass)) (PreH27 : (BubbleScanProperty cur n pass j)) ,
  (MinisterPermutation input input)

noncomputable def kings_game_entail_wit_5_2_split_goal_4 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) <= ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH2 : (j < ((n - 1) - pass))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= pass)) (PreH16 : (pass < (n - 1))) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= ((n - 1) - pass))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH25 : (MinisterPermutation input cur)) (PreH26 : (BubbleOuterProperty cur n pass)) (PreH27 : (BubbleScanProperty cur n pass j)) ,
  (FlatMinisters flat_cur input)

noncomputable def kings_game_entail_wit_6 : Prop :=
  (
forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
|--
  EX flat_cur_2 : (List Int), EX cur_2 : (List minister),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (1 <= king_left) ” &&
  “ (king_left <= 10) ” &&
  “ (1 <= king_right) ” &&
  “ (king_right <= 10) ” &&
  “ (((@Zlength minister) (input)) = n) ” &&
  “ (FlatMinisters input_flat input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((0 : Int) <= (pass + 1)) ” &&
  “ ((pass + 1) <= (n - 1)) ” &&
  “ (((@Zlength minister) (cur_2)) = n) ” &&
  “ (FlatMinisters flat_cur_2 cur_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur_2))) ” &&
  “ (MinisterPermutation input cur_2) ” &&
  “ (BubbleOuterProperty cur_2 n (pass + 1)) ”
  &&  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur_2)
) ∨
(
forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  TT && emp 
|--
  “ (BubbleOuterProperty input n (pass + 1)) ” &&
  “ (MinisterPermutation input input) ” &&
  “ (FlatMinisters flat_cur input) ”
  &&  emp
)

noncomputable def kings_game_entail_wit_6_split_goal_1 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (BubbleOuterProperty input n (pass + 1))

noncomputable def kings_game_entail_wit_6_split_goal_2 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (MinisterPermutation input input)

noncomputable def kings_game_entail_wit_6_split_goal_3 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j >= ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (FlatMinisters flat_cur input)

noncomputable def kings_game_return_wit_1 : Prop :=
  (
forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) ,
forall (PreH1 : (pass >= (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass <= (n - 1))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH22 : (MinisterPermutation input cur)) (PreH23 : (BubbleOuterProperty cur n pass)) ,
  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
|--
  EX output_flat : (List Int), EX output : (List minister),
  “ (FlatMinisters output_flat output) ” &&
  “ (KingsGameResult input king_left output) ”
  &&  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) output_flat)
) ∨
(
forall (input_flat : (List Int)) (input : (List minister)) (n : Int) (king_left : Int) (king_right : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) ,
forall (PreH1 : (pass >= (n - 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass <= (n - 1))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH22 : (MinisterPermutation input cur)) (PreH23 : (BubbleOuterProperty cur n pass)) ,
  TT && emp 
|--
  EX output : (List minister),
  “ (FlatMinisters flat_cur output) ” &&
  “ (KingsGameResult input king_left output) ”
  &&  emp
)

noncomputable def kings_game_partial_solve_wit_1 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (k : Int) ,
forall (PreH1 : (k < (2 * n))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= k)) (PreH16 : (k <= (2 * n))) ,
  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.seg ans (0 : Int) k ((@sublist Int) ((0 : Int)) (k) (input_flat)))
  ** (intArray.undef_seg ans k (2 * n))
|--
  “ (k < (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (1 <= king_left) ” &&
  “ (king_left <= 10) ” &&
  “ (1 <= king_right) ” &&
  “ (king_right <= 10) ” &&
  “ (((@Zlength minister) (input)) = n) ” &&
  “ (((@Zlength Int) (input_flat)) = (2 * n)) ” &&
  “ (FlatMinisters input_flat input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= (2 * n)) ”
  &&  (((ministers + (k * sizeof(INT)))) # Int |-> ((Znth k input_flat (0 : Int))))
  ** (intArray.missing_i ministers k (0 : Int) (2 * n) input_flat)
  ** (intArray.seg ans (0 : Int) k ((@sublist Int) ((0 : Int)) (k) (input_flat)))
  ** (intArray.undef_seg ans k (2 * n))

noncomputable def kings_game_partial_solve_wit_2 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (k : Int) ,
forall (PreH1 : (k < (2 * n))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Int) (input_flat)) = (2 * n))) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= k)) (PreH16 : (k <= (2 * n))) ,
  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.seg ans (0 : Int) k ((@sublist Int) ((0 : Int)) (k) (input_flat)))
  ** (intArray.undef_seg ans k (2 * n))
|--
  “ (k < (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (1 <= king_left) ” &&
  “ (king_left <= 10) ” &&
  “ (1 <= king_right) ” &&
  “ (king_right <= 10) ” &&
  “ (((@Zlength minister) (input)) = n) ” &&
  “ (((@Zlength Int) (input_flat)) = (2 * n)) ” &&
  “ (FlatMinisters input_flat input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= (2 * n)) ”
  &&  (((ans + (k * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ans (k + 1) (2 * n))
  ** (intArray.full ministers (2 * n) input_flat)
  ** (intArray.seg ans (0 : Int) k ((@sublist Int) ((0 : Int)) (k) (input_flat)))

noncomputable def kings_game_partial_solve_wit_3 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ministers (2 * n) input_flat)
  ** (intArray.full ans (2 * n) flat_cur)
|--
  “ (j < ((n - 1) - pass)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (1 <= king_left) ” &&
  “ (king_left <= 10) ” &&
  “ (1 <= king_right) ” &&
  “ (king_right <= 10) ” &&
  “ (((@Zlength minister) (input)) = n) ” &&
  “ (FlatMinisters input_flat input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((0 : Int) <= pass) ” &&
  “ (pass < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - pass)) ” &&
  “ (((@Zlength minister) (cur)) = n) ” &&
  “ (FlatMinisters flat_cur cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur))) ” &&
  “ (MinisterPermutation input cur) ” &&
  “ (BubbleOuterProperty cur n pass) ” &&
  “ (BubbleScanProperty cur n pass j) ”
  &&  (((ans + ((2 * j) * sizeof(INT)))) # Int |-> ((Znth (2 * j) flat_cur (0 : Int))))
  ** (intArray.missing_i ans (2 * j) (0 : Int) (2 * n) flat_cur)
  ** (intArray.full ministers (2 * n) input_flat)

noncomputable def kings_game_partial_solve_wit_4 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (j < ((n - 1) - pass)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (1 <= king_left) ” &&
  “ (king_left <= 10) ” &&
  “ (1 <= king_right) ” &&
  “ (king_right <= 10) ” &&
  “ (((@Zlength minister) (input)) = n) ” &&
  “ (FlatMinisters input_flat input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((0 : Int) <= pass) ” &&
  “ (pass < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - pass)) ” &&
  “ (((@Zlength minister) (cur)) = n) ” &&
  “ (FlatMinisters flat_cur cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur))) ” &&
  “ (MinisterPermutation input cur) ” &&
  “ (BubbleOuterProperty cur n pass) ” &&
  “ (BubbleScanProperty cur n pass j) ”
  &&  (((ans + (((2 * j) + 1) * sizeof(INT)))) # Int |-> ((Znth ((2 * j) + 1) flat_cur (0 : Int))))
  ** (intArray.missing_i ans ((2 * j) + 1) (0 : Int) (2 * n) flat_cur)
  ** (intArray.full ministers (2 * n) input_flat)

noncomputable def kings_game_partial_solve_wit_5 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (j < ((n - 1) - pass)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (1 <= king_left) ” &&
  “ (king_left <= 10) ” &&
  “ (1 <= king_right) ” &&
  “ (king_right <= 10) ” &&
  “ (((@Zlength minister) (input)) = n) ” &&
  “ (FlatMinisters input_flat input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((0 : Int) <= pass) ” &&
  “ (pass < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - pass)) ” &&
  “ (((@Zlength minister) (cur)) = n) ” &&
  “ (FlatMinisters flat_cur cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur))) ” &&
  “ (MinisterPermutation input cur) ” &&
  “ (BubbleOuterProperty cur n pass) ” &&
  “ (BubbleScanProperty cur n pass j) ”
  &&  (((ans + ((2 * (j + 1)) * sizeof(INT)))) # Int |-> ((Znth (2 * (j + 1)) flat_cur (0 : Int))))
  ** (intArray.missing_i ans (2 * (j + 1)) (0 : Int) (2 * n) flat_cur)
  ** (intArray.full ministers (2 * n) input_flat)

noncomputable def kings_game_partial_solve_wit_6 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (j < ((n - 1) - pass))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((0 : Int) <= pass)) (PreH15 : (pass < (n - 1))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j <= ((n - 1) - pass))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : (MinisterPermutation input cur)) (PreH25 : (BubbleOuterProperty cur n pass)) (PreH26 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ (j < ((n - 1) - pass)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (1 <= king_left) ” &&
  “ (king_left <= 10) ” &&
  “ (1 <= king_right) ” &&
  “ (king_right <= 10) ” &&
  “ (((@Zlength minister) (input)) = n) ” &&
  “ (FlatMinisters input_flat input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((0 : Int) <= pass) ” &&
  “ (pass < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - pass)) ” &&
  “ (((@Zlength minister) (cur)) = n) ” &&
  “ (FlatMinisters flat_cur cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur))) ” &&
  “ (MinisterPermutation input cur) ” &&
  “ (BubbleOuterProperty cur n pass) ” &&
  “ (BubbleScanProperty cur n pass j) ”
  &&  (((ans + (((2 * (j + 1)) + 1) * sizeof(INT)))) # Int |-> ((Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))
  ** (intArray.missing_i ans ((2 * (j + 1)) + 1) (0 : Int) (2 * n) flat_cur)
  ** (intArray.full ministers (2 * n) input_flat)

noncomputable def kings_game_partial_solve_wit_7 : Prop :=
  forall (input_flat : (List Int)) (input : (List minister)) (ministers : Int) (n : Int) (king_left : Int) (king_right : Int) (ans : Int) (flat_cur : (List Int)) (cur : (List minister)) (pass : Int) (j : Int) ,
forall (PreH1 : (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) > ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int))))) (PreH2 : (j < ((n - 1) - pass))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input)))) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input)))) (PreH15 : ((0 : Int) <= pass)) (PreH16 : (pass < (n - 1))) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j <= ((n - 1) - pass))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur)))) (PreH25 : (MinisterPermutation input cur)) (PreH26 : (BubbleOuterProperty cur n pass)) (PreH27 : (BubbleScanProperty cur n pass j)) ,
  (intArray.full ans (2 * n) flat_cur)
  ** (intArray.full ministers (2 * n) input_flat)
|--
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength minister) (cur)) = n) ” &&
  “ (FlatMinisters flat_cur cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur))) ” &&
  “ (((Znth (2 * j) flat_cur (0 : Int)) * (Znth ((2 * j) + 1) flat_cur (0 : Int))) > ((Znth (2 * (j + 1)) flat_cur (0 : Int)) * (Znth ((2 * (j + 1)) + 1) flat_cur (0 : Int)))) ” &&
  “ (j < ((n - 1) - pass)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (1 <= king_left) ” &&
  “ (king_left <= 10) ” &&
  “ (1 <= king_right) ” &&
  “ (king_right <= 10) ” &&
  “ (((@Zlength minister) (input)) = n) ” &&
  “ (FlatMinisters input_flat input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (input))) ” &&
  “ ((0 : Int) <= pass) ” &&
  “ (pass < (n - 1)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((n - 1) - pass)) ” &&
  “ (((@Zlength minister) (cur)) = n) ” &&
  “ (FlatMinisters flat_cur cur) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_left) (cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_left) (cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map minister Int) (minister_right) (cur))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10)) ((@List.map minister Int) (minister_right) (cur))) ” &&
  “ (MinisterPermutation input cur) ” &&
  “ (BubbleOuterProperty cur n pass) ” &&
  “ (BubbleScanProperty cur n pass j) ”
  &&  (intArray.full ans (2 * n) flat_cur)
  ** (intArray.full ministers (2 * n) input_flat)


structure VC_Correct : Type where
  proof_of_swap_ministers_safety_wit_1 : swap_ministers_safety_wit_1
  proof_of_swap_ministers_safety_wit_2 : swap_ministers_safety_wit_2
  proof_of_swap_ministers_safety_wit_3 : swap_ministers_safety_wit_3
  proof_of_swap_ministers_safety_wit_4 : swap_ministers_safety_wit_4
  proof_of_swap_ministers_safety_wit_5 : swap_ministers_safety_wit_5
  proof_of_swap_ministers_safety_wit_6 : swap_ministers_safety_wit_6
  proof_of_swap_ministers_safety_wit_7 : swap_ministers_safety_wit_7
  proof_of_swap_ministers_safety_wit_8 : swap_ministers_safety_wit_8
  proof_of_swap_ministers_safety_wit_9 : swap_ministers_safety_wit_9
  proof_of_swap_ministers_safety_wit_10 : swap_ministers_safety_wit_10
  proof_of_swap_ministers_safety_wit_11 : swap_ministers_safety_wit_11
  proof_of_swap_ministers_safety_wit_12 : swap_ministers_safety_wit_12
  proof_of_swap_ministers_safety_wit_13 : swap_ministers_safety_wit_13
  proof_of_swap_ministers_safety_wit_14 : swap_ministers_safety_wit_14
  proof_of_swap_ministers_safety_wit_15 : swap_ministers_safety_wit_15
  proof_of_swap_ministers_safety_wit_16 : swap_ministers_safety_wit_16
  proof_of_swap_ministers_safety_wit_17 : swap_ministers_safety_wit_17
  proof_of_swap_ministers_safety_wit_18 : swap_ministers_safety_wit_18
  proof_of_swap_ministers_safety_wit_19 : swap_ministers_safety_wit_19
  proof_of_swap_ministers_safety_wit_20 : swap_ministers_safety_wit_20
  proof_of_swap_ministers_safety_wit_21 : swap_ministers_safety_wit_21
  proof_of_swap_ministers_safety_wit_22 : swap_ministers_safety_wit_22
  proof_of_swap_ministers_safety_wit_23 : swap_ministers_safety_wit_23
  proof_of_swap_ministers_safety_wit_24 : swap_ministers_safety_wit_24
  proof_of_swap_ministers_partial_solve_wit_1 : swap_ministers_partial_solve_wit_1
  proof_of_swap_ministers_partial_solve_wit_2 : swap_ministers_partial_solve_wit_2
  proof_of_swap_ministers_partial_solve_wit_3 : swap_ministers_partial_solve_wit_3
  proof_of_swap_ministers_partial_solve_wit_4 : swap_ministers_partial_solve_wit_4
  proof_of_swap_ministers_partial_solve_wit_5 : swap_ministers_partial_solve_wit_5
  proof_of_swap_ministers_partial_solve_wit_6 : swap_ministers_partial_solve_wit_6
  proof_of_swap_ministers_partial_solve_wit_7 : swap_ministers_partial_solve_wit_7
  proof_of_swap_ministers_partial_solve_wit_8 : swap_ministers_partial_solve_wit_8
  proof_of_kings_game_safety_wit_1 : kings_game_safety_wit_1
  proof_of_kings_game_safety_wit_2 : kings_game_safety_wit_2
  proof_of_kings_game_safety_wit_3 : kings_game_safety_wit_3
  proof_of_kings_game_safety_wit_4 : kings_game_safety_wit_4
  proof_of_kings_game_safety_wit_5 : kings_game_safety_wit_5
  proof_of_kings_game_safety_wit_6 : kings_game_safety_wit_6
  proof_of_kings_game_safety_wit_7 : kings_game_safety_wit_7
  proof_of_kings_game_safety_wit_8 : kings_game_safety_wit_8
  proof_of_kings_game_safety_wit_9 : kings_game_safety_wit_9
  proof_of_kings_game_safety_wit_10 : kings_game_safety_wit_10
  proof_of_kings_game_safety_wit_11 : kings_game_safety_wit_11
  proof_of_kings_game_safety_wit_12 : kings_game_safety_wit_12
  proof_of_kings_game_safety_wit_13 : kings_game_safety_wit_13
  proof_of_kings_game_safety_wit_14 : kings_game_safety_wit_14
  proof_of_kings_game_safety_wit_15 : kings_game_safety_wit_15
  proof_of_kings_game_safety_wit_16 : kings_game_safety_wit_16
  proof_of_kings_game_safety_wit_17 : kings_game_safety_wit_17
  proof_of_kings_game_safety_wit_18 : kings_game_safety_wit_18
  proof_of_kings_game_safety_wit_19 : kings_game_safety_wit_19
  proof_of_kings_game_safety_wit_20 : kings_game_safety_wit_20
  proof_of_kings_game_safety_wit_21 : kings_game_safety_wit_21
  proof_of_kings_game_safety_wit_22 : kings_game_safety_wit_22
  proof_of_kings_game_safety_wit_23 : kings_game_safety_wit_23
  proof_of_kings_game_safety_wit_24 : kings_game_safety_wit_24
  proof_of_kings_game_safety_wit_25 : kings_game_safety_wit_25
  proof_of_kings_game_safety_wit_26 : kings_game_safety_wit_26
  proof_of_kings_game_safety_wit_27 : kings_game_safety_wit_27
  proof_of_kings_game_safety_wit_28 : kings_game_safety_wit_28
  proof_of_kings_game_safety_wit_31 : kings_game_safety_wit_31
  proof_of_kings_game_safety_wit_32 : kings_game_safety_wit_32
  proof_of_kings_game_safety_wit_33 : kings_game_safety_wit_33
  proof_of_kings_game_safety_wit_34 : kings_game_safety_wit_34
  proof_of_kings_game_safety_wit_35 : kings_game_safety_wit_35
  proof_of_kings_game_safety_wit_36 : kings_game_safety_wit_36
  proof_of_kings_game_safety_wit_37 : kings_game_safety_wit_37
  proof_of_kings_game_safety_wit_38 : kings_game_safety_wit_38
  proof_of_kings_game_partial_solve_wit_1 : kings_game_partial_solve_wit_1
  proof_of_kings_game_partial_solve_wit_2 : kings_game_partial_solve_wit_2
  proof_of_kings_game_partial_solve_wit_3 : kings_game_partial_solve_wit_3
  proof_of_kings_game_partial_solve_wit_4 : kings_game_partial_solve_wit_4
  proof_of_kings_game_partial_solve_wit_5 : kings_game_partial_solve_wit_5
  proof_of_kings_game_partial_solve_wit_6 : kings_game_partial_solve_wit_6
  proof_of_kings_game_partial_solve_wit_7 : kings_game_partial_solve_wit_7
  proof_of_swap_ministers_return_wit_1 : swap_ministers_return_wit_1
  proof_of_kings_game_safety_wit_29 : kings_game_safety_wit_29
  proof_of_kings_game_safety_wit_30 : kings_game_safety_wit_30
  proof_of_kings_game_entail_wit_1 : kings_game_entail_wit_1
  proof_of_kings_game_entail_wit_2 : kings_game_entail_wit_2
  proof_of_kings_game_entail_wit_3 : kings_game_entail_wit_3
  proof_of_kings_game_entail_wit_4 : kings_game_entail_wit_4
  proof_of_kings_game_entail_wit_5_1 : kings_game_entail_wit_5_1
  proof_of_kings_game_entail_wit_5_2 : kings_game_entail_wit_5_2
  proof_of_kings_game_entail_wit_6 : kings_game_entail_wit_6
  proof_of_kings_game_return_wit_1 : kings_game_return_wit_1

end SimpleC.EE.LLM_bench.Algorithms.kings_game.kings_game_goal
