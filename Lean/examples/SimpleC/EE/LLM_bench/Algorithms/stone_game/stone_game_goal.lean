import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_lib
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

noncomputable def stone_game_safety_wit_1 : Prop :=
  forall (xs : (List Int)) (rows : (List (List Int))) (piles : Int) (n : Int) (dp : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : ((Z.rem n 2) = (0 : Int))) (PreH4 : ((Z.rem (sum (xs)) 2) = 1)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 500)))) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i rows __default))) = n))) (PreH8 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < n)) ∧ ((0 : Int) <= j)) ∧ (j < n)) -> ((Znth j (Znth i rows __default) (0 : Int)) = (0 : Int)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (intArray.full piles n xs)
  ** (intPtrArray2.full dp n rows)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def stone_game_safety_wit_2 : Prop :=
  forall (xs : (List Int)) (rows : (List (List Int))) (piles : Int) (n : Int) (dp : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : ((Z.rem n 2) = (0 : Int))) (PreH4 : ((Z.rem (sum (xs)) 2) = 1)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 500)))) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i rows __default))) = n))) (PreH8 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < n)) ∧ ((0 : Int) <= j)) ∧ (j < n)) -> ((Znth j (Znth i rows __default) (0 : Int)) = (0 : Int)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (intArray.full piles n xs)
  ** (intPtrArray2.full dp n rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def stone_game_safety_wit_3 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : (((0 : Int) <= i) -> (((@Zlength Int) ((Znth i table __default))) = n))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : (SGOuter xs table n i)) ,
  ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full piles n xs)
  ** (intPtrArray2.full dp n table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def stone_game_safety_wit_4 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (SGOuter xs table n i)) (PreH12 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.full row_ptr n ((@replace_Znth Int) (i) ((Znth i xs (0 : Int))) ((Znth i table __default))))
  ** (intArray.full piles n xs)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def stone_game_safety_wit_5 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (SGOuter xs table n i)) (PreH12 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.full row_ptr n ((@replace_Znth Int) (i) ((Znth i xs (0 : Int))) ((Znth i table __default))))
  ** (intArray.full piles n xs)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def stone_game_safety_wit_6 : Prop :=
  (
forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (((@Zlength Int) ((Znth (i + 1) table __default))) = n)) ,
  (intArray.full row_ptr n (Znth (i + 1) table __default))
  ** (intArray.full piles n xs)
  ** ((( &( "take_left" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (SGRest dp n (i + 1) row_ptr table)
  ** (((dp + ((i + 1) * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int)))) ”
) ∨
(
forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (((@Zlength Int) ((Znth (i + 1) table __default))) = n)) ,
  (intArray.full row_ptr n (Znth (i + 1) table __default))
  ** (intArray.full piles n xs)
  ** ((( &( "take_left" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (SGRest dp n (i + 1) row_ptr table)
  ** (((dp + ((i + 1) * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int)))) ”
)

noncomputable def stone_game_safety_wit_6_split_goal_1 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (((@Zlength Int) ((Znth (i + 1) table __default))) = n)) ,
  (intArray.full row_ptr n (Znth (i + 1) table __default))
  ** (intArray.full piles n xs)
  ** ((( &( "take_left" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (SGRest dp n (i + 1) row_ptr table)
  ** (((dp + ((i + 1) * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))) <= INT_MAX) ”

noncomputable def stone_game_safety_wit_6_split_goal_2 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (((@Zlength Int) ((Znth (i + 1) table __default))) = n)) ,
  (intArray.full row_ptr n (Znth (i + 1) table __default))
  ** (intArray.full piles n xs)
  ** ((( &( "take_left" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (SGRest dp n (i + 1) row_ptr table)
  ** (((dp + ((i + 1) * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((INT_MIN) <= ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int)))) ”

noncomputable def stone_game_safety_wit_7 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (((@Zlength Int) ((Znth (i + 1) table __default))) = n)) ,
  (intArray.full piles n xs)
  ** ((( &( "take_left" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (SGRest dp n (i + 1) row_ptr table)
  ** (((dp + ((i + 1) * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth (i + 1) table __default))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def stone_game_safety_wit_8 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (((@Zlength Int) ((Znth (i + 1) table __default))) = n)) ,
  (intArray.full piles n xs)
  ** ((( &( "take_left" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (SGRest dp n (i + 1) row_ptr table)
  ** (((dp + ((i + 1) * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth (i + 1) table __default))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def stone_game_safety_wit_9 : Prop :=
  (
forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH15 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full row_ptr n (Znth i table __default))
  ** (intArray.full piles n xs)
  ** ((( &( "take_right" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "take_left" ) )) # Int |-> (take_left))
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int)))) ”
) ∨
(
forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH15 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full row_ptr n (Znth i table __default))
  ** (intArray.full piles n xs)
  ** ((( &( "take_right" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "take_left" ) )) # Int |-> (take_left))
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int)))) ”
)

noncomputable def stone_game_safety_wit_9_split_goal_1 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH15 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full row_ptr n (Znth i table __default))
  ** (intArray.full piles n xs)
  ** ((( &( "take_right" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "take_left" ) )) # Int |-> (take_left))
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int))) <= INT_MAX) ”

noncomputable def stone_game_safety_wit_9_split_goal_2 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH15 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full row_ptr n (Znth i table __default))
  ** (intArray.full piles n xs)
  ** ((( &( "take_right" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "take_left" ) )) # Int |-> (take_left))
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((INT_MIN) <= ((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int)))) ”

noncomputable def stone_game_safety_wit_10 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH15 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full piles n xs)
  ** ((( &( "take_right" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "take_left" ) )) # Int |-> (take_left))
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth i table __default))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def stone_game_safety_wit_11 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH15 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full piles n xs)
  ** ((( &( "take_right" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "take_left" ) )) # Int |-> (take_left))
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth i table __default))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def stone_game_safety_wit_12 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (take_left >= ((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int))))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j < n)) (PreH14 : (SGInner xs table n i j)) (PreH15 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH16 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full row_ptr n ((@replace_Znth Int) (j) (take_left) ((Znth i table __default))))
  ** (intArray.full piles n xs)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def stone_game_safety_wit_13 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (take_left < ((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int))))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j < n)) (PreH14 : (SGInner xs table n i j)) (PreH15 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH16 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full row_ptr n ((@replace_Znth Int) (j) (((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int)))) ((Znth i table __default))))
  ** (intArray.full piles n xs)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def stone_game_safety_wit_14 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Int) ((Znth i table __default))) = n)) (PreH15 : (((i + 1) < n) -> (((@Zlength Int) ((Znth (i + 1) table __default))) = n))) (PreH16 : (SGInner xs table n i j)) ,
  ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full piles n xs)
  ** (intPtrArray2.full dp n table)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def stone_game_safety_wit_15 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : (SGOuter xs table n (-1))) (PreH10 : (((@Zlength Int) ((Znth (0 : Int) table __default))) = n)) ,
  ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full piles n xs)
  ** (SGRest dp n (0 : Int) row_ptr table)
  ** (((dp + ((0 : Int) * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth (0 : Int) table __default))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def stone_game_safety_wit_16 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : (SGOuter xs table n (-1))) (PreH10 : (((@Zlength Int) ((Znth (0 : Int) table __default))) = n)) ,
  ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full piles n xs)
  ** (SGRest dp n (0 : Int) row_ptr table)
  ** (((dp + ((0 : Int) * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth (0 : Int) table __default))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def stone_game_safety_wit_17 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : (SGOuter xs table n (-1))) (PreH10 : (((@Zlength Int) ((Znth (0 : Int) table __default))) = n)) ,
  ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full piles n xs)
  ** (SGRest dp n (0 : Int) row_ptr table)
  ** (((dp + ((0 : Int) * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth (0 : Int) table __default))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def stone_game_safety_wit_18 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : (SGOuter xs table n (-1))) (PreH10 : (((@Zlength Int) ((Znth (0 : Int) table __default))) = n)) ,
  (intArray.full row_ptr n (Znth (0 : Int) table __default))
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full piles n xs)
  ** (SGRest dp n (0 : Int) row_ptr table)
  ** (((dp + ((0 : Int) * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def stone_game_entail_wit_1 : Prop :=
  (
forall (xs : (List Int)) (rows : (List (List Int))) (piles : Int) (n : Int) (dp : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : ((Z.rem n 2) = (0 : Int))) (PreH4 : ((Z.rem (sum (xs)) 2) = 1)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 500)))) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i rows __default))) = n))) (PreH8 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < n)) ∧ ((0 : Int) <= j)) ∧ (j < n)) -> ((Znth j (Znth i rows __default) (0 : Int)) = (0 : Int)))) ,
  (intArray.full piles n xs)
  ** (intPtrArray2.full dp n rows)
|--
  EX table : (List (List Int)),
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table n) ” &&
  “ (SGBounded table n) ” &&
  “ (((@Zlength (List Int)) (table)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n)) ” &&
  “ (((0 : Int) <= (n - 1)) -> (((@Zlength Int) ((Znth (n - 1) table __default))) = n)) ” &&
  “ ((-1) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (SGOuter xs table n (n - 1)) ”
  &&  (intArray.full piles n xs)
  ** (intPtrArray2.full dp n table)
) ∨
(
forall (xs : (List Int)) (rows : (List (List Int))) (n : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : ((Z.rem n 2) = (0 : Int))) (PreH4 : ((Z.rem (sum (xs)) 2) = 1)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 500)))) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i rows __default))) = n))) (PreH8 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < n)) ∧ ((0 : Int) <= j)) ∧ (j < n)) -> ((Znth j (Znth i rows __default) (0 : Int)) = (0 : Int)))) ,
  TT && emp 
|--
  “ (SGOuter xs rows n (n - 1)) ” &&
  “ (SGBounded rows n) ” &&
  “ (SGShape rows n) ” &&
  “ (SGPiles xs) ” &&
  “ (((@Zlength Int) (xs)) = n) ”
  &&  emp
)

noncomputable def stone_game_entail_wit_1_split_goal_1 : Prop :=
  forall (xs : (List Int)) (rows : (List (List Int))) (n : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : ((Z.rem n 2) = (0 : Int))) (PreH4 : ((Z.rem (sum (xs)) 2) = 1)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 500)))) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i rows __default))) = n))) (PreH8 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < n)) ∧ ((0 : Int) <= j)) ∧ (j < n)) -> ((Znth j (Znth i rows __default) (0 : Int)) = (0 : Int)))) ,
  (SGOuter xs rows n (n - 1))

noncomputable def stone_game_entail_wit_1_split_goal_2 : Prop :=
  forall (xs : (List Int)) (rows : (List (List Int))) (n : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : ((Z.rem n 2) = (0 : Int))) (PreH4 : ((Z.rem (sum (xs)) 2) = 1)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 500)))) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i rows __default))) = n))) (PreH8 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < n)) ∧ ((0 : Int) <= j)) ∧ (j < n)) -> ((Znth j (Znth i rows __default) (0 : Int)) = (0 : Int)))) ,
  (SGBounded rows n)

noncomputable def stone_game_entail_wit_1_split_goal_3 : Prop :=
  forall (xs : (List Int)) (rows : (List (List Int))) (n : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : ((Z.rem n 2) = (0 : Int))) (PreH4 : ((Z.rem (sum (xs)) 2) = 1)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 500)))) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i rows __default))) = n))) (PreH8 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < n)) ∧ ((0 : Int) <= j)) ∧ (j < n)) -> ((Znth j (Znth i rows __default) (0 : Int)) = (0 : Int)))) ,
  (SGShape rows n)

noncomputable def stone_game_entail_wit_1_split_goal_4 : Prop :=
  forall (xs : (List Int)) (rows : (List (List Int))) (n : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : ((Z.rem n 2) = (0 : Int))) (PreH4 : ((Z.rem (sum (xs)) 2) = 1)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 500)))) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i rows __default))) = n))) (PreH8 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < n)) ∧ ((0 : Int) <= j)) ∧ (j < n)) -> ((Znth j (Znth i rows __default) (0 : Int)) = (0 : Int)))) ,
  (SGPiles xs)

noncomputable def stone_game_entail_wit_1_split_goal_5 : Prop :=
  forall (xs : (List Int)) (rows : (List (List Int))) (n : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : ((Z.rem n 2) = (0 : Int))) (PreH4 : ((Z.rem (sum (xs)) 2) = 1)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i xs (0 : Int))) ∧ ((Znth i xs (0 : Int)) <= 500)))) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i rows __default))) = n))) (PreH8 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < n)) ∧ ((0 : Int) <= j)) ∧ (j < n)) -> ((Znth j (Znth i rows __default) (0 : Int)) = (0 : Int)))) ,
  (((@Zlength Int) (xs)) = n)

noncomputable def stone_game_entail_wit_2 : Prop :=
  (
forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : (((0 : Int) <= i) -> (((@Zlength Int) ((Znth i table __default))) = n))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : (SGOuter xs table n i)) ,
  (intArray.full piles n xs)
  ** (intPtrArray2.full dp n table)
|--
  EX table_2 : (List (List Int)), EX row_ptr : Int,
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (SGOuter xs table_2 n i) ” &&
  “ (((@Zlength Int) ((Znth i table_2 __default))) = n) ”
  &&  (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr table_2)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth i table_2 __default))
) ∨
(
forall (xs : (List Int)) (n : Int) (dp : Int) (table : (List (List Int))) (i : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : (((0 : Int) <= i) -> (((@Zlength Int) ((Znth i table __default))) = n))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : (SGOuter xs table n i)) ,
  (intArray.full row_ptr ((@Zlength Int) ((Znth i table __default))) (Znth i table __default))
  ** (intPtrArray2.missing_i dp n i row_ptr table)
|--
  EX table_2 : (List (List Int)),
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (SGOuter xs table_2 n i) ” &&
  “ (((@Zlength Int) ((Znth i table_2 __default))) = n) ”
  &&  (SGRest dp n i row_ptr table_2)
  ** (intArray.full row_ptr n (Znth i table_2 __default))
)

noncomputable def stone_game_entail_wit_3 : Prop :=
  (
forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (SGOuter xs table n i)) (PreH12 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full row_ptr n ((@replace_Znth Int) (i) ((Znth i xs (0 : Int))) ((Znth i table __default))))
  ** (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX table_2 : (List (List Int)),
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) ((Znth i table_2 __default))) = n) ” &&
  “ (((i + 1) < n) -> (((@Zlength Int) ((Znth (i + 1) table_2 __default))) = n)) ” &&
  “ (SGInner xs table_2 n i (i + 1)) ”
  &&  (intArray.full piles n xs)
  ** (intPtrArray2.full dp n table_2)
) ∨
(
forall (xs : (List Int)) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (SGOuter xs table n i)) (PreH12 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full row_ptr n ((@replace_Znth Int) (i) ((Znth i xs (0 : Int))) ((Znth i table __default))))
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX table_2 : (List (List Int)),
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) ((Znth i table_2 __default))) = n) ” &&
  “ (((i + 1) < n) -> (((@Zlength Int) ((Znth (i + 1) table_2 __default))) = n)) ” &&
  “ (SGInner xs table_2 n i (i + 1)) ”
  &&  (intPtrArray2.full dp n table_2)
)

noncomputable def stone_game_entail_wit_4 : Prop :=
  (
forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Int) ((Znth i table __default))) = n)) (PreH15 : (((i + 1) < n) -> (((@Zlength Int) ((Znth (i + 1) table __default))) = n))) (PreH16 : (SGInner xs table n i j)) ,
  (intArray.full piles n xs)
  ** (intPtrArray2.full dp n table)
|--
  EX table_2 : (List (List Int)), EX row_ptr : Int,
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j < n) ” &&
  “ (SGInner xs table_2 n i j) ” &&
  “ (((@Zlength Int) ((Znth (i + 1) table_2 __default))) = n) ”
  &&  (intArray.full piles n xs)
  ** (SGRest dp n (i + 1) row_ptr table_2)
  ** (((dp + ((i + 1) * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth (i + 1) table_2 __default))
) ∨
(
forall (xs : (List Int)) (n : Int) (dp : Int) (table : (List (List Int))) (i : Int) (j : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Int) ((Znth i table __default))) = n)) (PreH15 : (((i + 1) < n) -> (((@Zlength Int) ((Znth (i + 1) table __default))) = n))) (PreH16 : (SGInner xs table n i j)) ,
  (intArray.full row_ptr ((@Zlength Int) ((Znth (i + 1) table __default))) (Znth (i + 1) table __default))
  ** (intPtrArray2.missing_i dp n (i + 1) row_ptr table)
|--
  EX table_2 : (List (List Int)),
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j < n) ” &&
  “ (SGInner xs table_2 n i j) ” &&
  “ (((@Zlength Int) ((Znth (i + 1) table_2 __default))) = n) ”
  &&  (SGRest dp n (i + 1) row_ptr table_2)
  ** (intArray.full row_ptr n (Znth (i + 1) table_2 __default))
)

noncomputable def stone_game_entail_wit_5 : Prop :=
  (
forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (((@Zlength Int) ((Znth (i + 1) table __default))) = n)) ,
  (intArray.full row_ptr n (Znth (i + 1) table __default))
  ** (intArray.full piles n xs)
  ** (SGRest dp n (i + 1) row_ptr table)
  ** (((dp + ((i + 1) * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX table_2 : (List (List Int)), EX row_ptr_2 : Int,
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j < n) ” &&
  “ (SGInner xs table_2 n i j) ” &&
  “ (((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))) = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table_2 __default) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((Znth i table_2 __default))) = n) ”
  &&  (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr_2 table_2)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (intArray.full row_ptr_2 n (Znth i table_2 __default))
) ∨
(
forall (xs : (List Int)) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (((@Zlength Int) ((Znth (i + 1) table __default))) = n)) ,
  (intArray.full row_ptr n (Znth (i + 1) table __default))
  ** (SGRest dp n (i + 1) row_ptr table)
  ** (((dp + ((i + 1) * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX table_2 : (List (List Int)), EX row_ptr_2 : Int,
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j < n) ” &&
  “ (SGInner xs table_2 n i j) ” &&
  “ (((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))) = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table_2 __default) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((Znth i table_2 __default))) = n) ”
  &&  (SGRest dp n i row_ptr_2 table_2)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (intArray.full row_ptr_2 n (Znth i table_2 __default))
)

noncomputable def stone_game_entail_wit_6_1 : Prop :=
  (
forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (take_left >= ((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int))))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j < n)) (PreH14 : (SGInner xs table n i j)) (PreH15 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH16 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full row_ptr n ((@replace_Znth Int) (j) (take_left) ((Znth i table __default))))
  ** (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX table_2 : (List (List Int)),
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((@Zlength Int) ((Znth i table_2 __default))) = n) ” &&
  “ (((i + 1) < n) -> (((@Zlength Int) ((Znth (i + 1) table_2 __default))) = n)) ” &&
  “ (SGInner xs table_2 n i (j + 1)) ”
  &&  (intArray.full piles n xs)
  ** (intPtrArray2.full dp n table_2)
) ∨
(
forall (xs : (List Int)) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (take_left >= ((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int))))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j < n)) (PreH14 : (SGInner xs table n i j)) (PreH15 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH16 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full row_ptr n ((@replace_Znth Int) (j) (take_left) ((Znth i table __default))))
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX table_2 : (List (List Int)),
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((@Zlength Int) ((Znth i table_2 __default))) = n) ” &&
  “ (((i + 1) < n) -> (((@Zlength Int) ((Znth (i + 1) table_2 __default))) = n)) ” &&
  “ (SGInner xs table_2 n i (j + 1)) ”
  &&  (intPtrArray2.full dp n table_2)
)

noncomputable def stone_game_entail_wit_6_2 : Prop :=
  (
forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (take_left < ((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int))))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j < n)) (PreH14 : (SGInner xs table n i j)) (PreH15 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH16 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full row_ptr n ((@replace_Znth Int) (j) (((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int)))) ((Znth i table __default))))
  ** (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX table_2 : (List (List Int)),
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((@Zlength Int) ((Znth i table_2 __default))) = n) ” &&
  “ (((i + 1) < n) -> (((@Zlength Int) ((Znth (i + 1) table_2 __default))) = n)) ” &&
  “ (SGInner xs table_2 n i (j + 1)) ”
  &&  (intArray.full piles n xs)
  ** (intPtrArray2.full dp n table_2)
) ∨
(
forall (xs : (List Int)) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (take_left < ((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int))))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j < n)) (PreH14 : (SGInner xs table n i j)) (PreH15 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH16 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full row_ptr n ((@replace_Znth Int) (j) (((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int)))) ((Znth i table __default))))
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX table_2 : (List (List Int)),
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((@Zlength Int) ((Znth i table_2 __default))) = n) ” &&
  “ (((i + 1) < n) -> (((@Zlength Int) ((Znth (i + 1) table_2 __default))) = n)) ” &&
  “ (SGInner xs table_2 n i (j + 1)) ”
  &&  (intPtrArray2.full dp n table_2)
)

noncomputable def stone_game_entail_wit_7 : Prop :=
  (
forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Int) ((Znth i table __default))) = n)) (PreH15 : (((i + 1) < n) -> (((@Zlength Int) ((Znth (i + 1) table __default))) = n))) (PreH16 : (SGInner xs table n i j)) ,
  (intArray.full piles n xs)
  ** (intPtrArray2.full dp n table)
|--
  EX table_2 : (List (List Int)),
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ (((0 : Int) <= (i - 1)) -> (((@Zlength Int) ((Znth (i - 1) table_2 __default))) = n)) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ (SGOuter xs table_2 n (i - 1)) ”
  &&  (intArray.full piles n xs)
  ** (intPtrArray2.full dp n table_2)
) ∨
(
forall (xs : (List Int)) (n : Int) (table : (List (List Int))) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Int) ((Znth i table __default))) = n)) (PreH15 : (((i + 1) < n) -> (((@Zlength Int) ((Znth (i + 1) table __default))) = n))) (PreH16 : (SGInner xs table n i j)) ,
  TT && emp 
|--
  “ (SGOuter xs table n (i - 1)) ”
  &&  emp
)

noncomputable def stone_game_entail_wit_7_split_goal_1 : Prop :=
  forall (xs : (List Int)) (n : Int) (table : (List (List Int))) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Int) ((Znth i table __default))) = n)) (PreH15 : (((i + 1) < n) -> (((@Zlength Int) ((Znth (i + 1) table __default))) = n))) (PreH16 : (SGInner xs table n i j)) ,
  (SGOuter xs table n (i - 1))

noncomputable def stone_game_entail_wit_8 : Prop :=
  (
forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : (((0 : Int) <= i) -> (((@Zlength Int) ((Znth i table __default))) = n))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : (SGOuter xs table n i)) ,
  (intArray.full piles n xs)
  ** (intPtrArray2.full dp n table)
|--
  EX table_2 : (List (List Int)), EX row_ptr : Int,
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ (SGOuter xs table_2 n (-1)) ” &&
  “ (((@Zlength Int) ((Znth (0 : Int) table_2 __default))) = n) ”
  &&  (intArray.full piles n xs)
  ** (SGRest dp n (0 : Int) row_ptr table_2)
  ** (((dp + ((0 : Int) * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth (0 : Int) table_2 __default))
) ∨
(
forall (xs : (List Int)) (n : Int) (dp : Int) (table : (List (List Int))) (i : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : (((0 : Int) <= i) -> (((@Zlength Int) ((Znth i table __default))) = n))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : (SGOuter xs table n i)) ,
  (intArray.full row_ptr ((@Zlength Int) ((Znth (0 : Int) table __default))) (Znth (0 : Int) table __default))
  ** (intPtrArray2.missing_i dp n (0 : Int) row_ptr table)
|--
  EX table_2 : (List (List Int)),
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table_2 n) ” &&
  “ (SGBounded table_2 n) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table_2 __default))) = n)) ” &&
  “ (SGOuter xs table_2 n (-1)) ” &&
  “ (((@Zlength Int) ((Znth (0 : Int) table_2 __default))) = n) ”
  &&  (SGRest dp n (0 : Int) row_ptr table_2)
  ** (intArray.full row_ptr n (Znth (0 : Int) table_2 __default))
)

noncomputable def stone_game_return_wit_1 : Prop :=
  (
forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (n - 1) (Znth (0 : Int) table __default) (0 : Int)) <= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : (SGOuter xs table n (-1))) (PreH11 : (((@Zlength Int) ((Znth (0 : Int) table __default))) = n)) ,
  (intArray.full row_ptr n (Znth (0 : Int) table __default))
  ** (intArray.full piles n xs)
  ** (SGRest dp n (0 : Int) row_ptr table)
  ** (((dp + ((0 : Int) * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX table_2 : (List (List Int)),
  “ (StoneResult xs (0 : Int)) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i table_2 __default))) = n)) ” &&
  “ forall (i : Int), forall (j : Int), (((((0 : Int) <= i) ∧ (i <= j)) ∧ (j < n)) -> ((Znth j (Znth i table_2 __default) (0 : Int)) = (stone_score (xs) (i) (j)))) ”
  &&  (intArray.full piles n xs)
  ** (intPtrArray2.full dp n table_2)
) ∨
(
forall (xs : (List Int)) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (n - 1) (Znth (0 : Int) table __default) (0 : Int)) <= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : (SGOuter xs table n (-1))) (PreH11 : (((@Zlength Int) ((Znth (0 : Int) table __default))) = n)) ,
  (intArray.full row_ptr n (Znth (0 : Int) table __default))
  ** (SGRest dp n (0 : Int) row_ptr table)
  ** (((dp + ((0 : Int) * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX table_2 : (List (List Int)),
  “ (StoneResult xs (0 : Int)) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i table_2 __default))) = n)) ” &&
  “ forall (i : Int), forall (j : Int), (((((0 : Int) <= i) ∧ (i <= j)) ∧ (j < n)) -> ((Znth j (Znth i table_2 __default) (0 : Int)) = (stone_score (xs) (i) (j)))) ”
  &&  (intPtrArray2.full dp n table_2)
)

noncomputable def stone_game_return_wit_2 : Prop :=
  (
forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (n - 1) (Znth (0 : Int) table __default) (0 : Int)) > (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : (SGOuter xs table n (-1))) (PreH11 : (((@Zlength Int) ((Znth (0 : Int) table __default))) = n)) ,
  (intArray.full row_ptr n (Znth (0 : Int) table __default))
  ** (intArray.full piles n xs)
  ** (SGRest dp n (0 : Int) row_ptr table)
  ** (((dp + ((0 : Int) * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX table_2 : (List (List Int)),
  “ (StoneResult xs 1) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i table_2 __default))) = n)) ” &&
  “ forall (i : Int), forall (j : Int), (((((0 : Int) <= i) ∧ (i <= j)) ∧ (j < n)) -> ((Znth j (Znth i table_2 __default) (0 : Int)) = (stone_score (xs) (i) (j)))) ”
  &&  (intArray.full piles n xs)
  ** (intPtrArray2.full dp n table_2)
) ∨
(
forall (xs : (List Int)) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (n - 1) (Znth (0 : Int) table __default) (0 : Int)) > (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : (SGOuter xs table n (-1))) (PreH11 : (((@Zlength Int) ((Znth (0 : Int) table __default))) = n)) ,
  (intArray.full row_ptr n (Znth (0 : Int) table __default))
  ** (SGRest dp n (0 : Int) row_ptr table)
  ** (((dp + ((0 : Int) * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX table_2 : (List (List Int)),
  “ (StoneResult xs 1) ” &&
  “ (((@Zlength (List Int)) (table_2)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i table_2 __default))) = n)) ” &&
  “ forall (i : Int), forall (j : Int), (((((0 : Int) <= i) ∧ (i <= j)) ∧ (j < n)) -> ((Znth j (Znth i table_2 __default) (0 : Int)) = (stone_score (xs) (i) (j)))) ”
  &&  (intPtrArray2.full dp n table_2)
)

noncomputable def stone_game_partial_solve_wit_1 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (SGOuter xs table n i)) (PreH12 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth i table __default))
|--
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table n) ” &&
  “ (SGBounded table n) ” &&
  “ (((@Zlength (List Int)) (table)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (SGOuter xs table n i) ” &&
  “ (((@Zlength Int) ((Znth i table __default))) = n) ”
  &&  (((piles + (i * sizeof(INT)))) # Int |-> ((Znth i xs (0 : Int))))
  ** (intArray.missing_i piles i (0 : Int) n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth i table __default))

noncomputable def stone_game_partial_solve_wit_2 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (SGOuter xs table n i)) (PreH12 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth i table __default))
|--
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table n) ” &&
  “ (SGBounded table n) ” &&
  “ (((@Zlength (List Int)) (table)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (SGOuter xs table n i) ” &&
  “ (((@Zlength Int) ((Znth i table __default))) = n) ”
  &&  (((row_ptr + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i row_ptr i (0 : Int) n (Znth i table __default))
  ** (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def stone_game_partial_solve_wit_3 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (((@Zlength Int) ((Znth (i + 1) table __default))) = n)) ,
  (intArray.full piles n xs)
  ** (SGRest dp n (i + 1) row_ptr table)
  ** (((dp + ((i + 1) * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth (i + 1) table __default))
|--
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table n) ” &&
  “ (SGBounded table n) ” &&
  “ (((@Zlength (List Int)) (table)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j < n) ” &&
  “ (SGInner xs table n i j) ” &&
  “ (((@Zlength Int) ((Znth (i + 1) table __default))) = n) ”
  &&  (((piles + (i * sizeof(INT)))) # Int |-> ((Znth i xs (0 : Int))))
  ** (intArray.missing_i piles i (0 : Int) n xs)
  ** (SGRest dp n (i + 1) row_ptr table)
  ** (((dp + ((i + 1) * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth (i + 1) table __default))

noncomputable def stone_game_partial_solve_wit_4 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (((@Zlength Int) ((Znth (i + 1) table __default))) = n)) ,
  (intArray.full piles n xs)
  ** (SGRest dp n (i + 1) row_ptr table)
  ** (((dp + ((i + 1) * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth (i + 1) table __default))
|--
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table n) ” &&
  “ (SGBounded table n) ” &&
  “ (((@Zlength (List Int)) (table)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j < n) ” &&
  “ (SGInner xs table n i j) ” &&
  “ (((@Zlength Int) ((Znth (i + 1) table __default))) = n) ”
  &&  (((row_ptr + (j * sizeof(INT)))) # Int |-> ((Znth j (Znth (i + 1) table __default) (0 : Int))))
  ** (intArray.missing_i row_ptr j (0 : Int) n (Znth (i + 1) table __default))
  ** (intArray.full piles n xs)
  ** (SGRest dp n (i + 1) row_ptr table)
  ** (((dp + ((i + 1) * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def stone_game_partial_solve_wit_5 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH15 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth i table __default))
|--
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table n) ” &&
  “ (SGBounded table n) ” &&
  “ (((@Zlength (List Int)) (table)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j < n) ” &&
  “ (SGInner xs table n i j) ” &&
  “ (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((Znth i table __default))) = n) ”
  &&  (((piles + (j * sizeof(INT)))) # Int |-> ((Znth j xs (0 : Int))))
  ** (intArray.missing_i piles j (0 : Int) n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth i table __default))

noncomputable def stone_game_partial_solve_wit_6 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= j)) (PreH12 : (j < n)) (PreH13 : (SGInner xs table n i j)) (PreH14 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH15 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth i table __default))
|--
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table n) ” &&
  “ (SGBounded table n) ” &&
  “ (((@Zlength (List Int)) (table)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j < n) ” &&
  “ (SGInner xs table n i j) ” &&
  “ (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((Znth i table __default))) = n) ”
  &&  (((row_ptr + ((j - 1) * sizeof(INT)))) # Int |-> ((Znth (j - 1) (Znth i table __default) (0 : Int))))
  ** (intArray.missing_i row_ptr (j - 1) (0 : Int) n (Znth i table __default))
  ** (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def stone_game_partial_solve_wit_7 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (take_left >= ((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int))))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j < n)) (PreH14 : (SGInner xs table n i j)) (PreH15 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH16 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full row_ptr n (Znth i table __default))
  ** (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (take_left >= ((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int)))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table n) ” &&
  “ (SGBounded table n) ” &&
  “ (((@Zlength (List Int)) (table)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j < n) ” &&
  “ (SGInner xs table n i j) ” &&
  “ (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((Znth i table __default))) = n) ”
  &&  (((row_ptr + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i row_ptr j (0 : Int) n (Znth i table __default))
  ** (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def stone_game_partial_solve_wit_8 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) (i : Int) (j : Int) (take_left : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (take_left < ((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int))))) (PreH2 : (2 <= n)) (PreH3 : (n <= 500)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (SGPiles xs)) (PreH6 : (SGShape table n)) (PreH7 : (SGBounded table n)) (PreH8 : (((@Zlength (List Int)) (table)) = n)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= j)) (PreH13 : (j < n)) (PreH14 : (SGInner xs table n i j)) (PreH15 : (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int))))) (PreH16 : (((@Zlength Int) ((Znth i table __default))) = n)) ,
  (intArray.full row_ptr n (Znth i table __default))
  ** (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ (take_left < ((Znth j xs (0 : Int)) - (Znth (j - 1) (Znth i table __default) (0 : Int)))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table n) ” &&
  “ (SGBounded table n) ” &&
  “ (((@Zlength (List Int)) (table)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j < n) ” &&
  “ (SGInner xs table n i j) ” &&
  “ (take_left = ((Znth i xs (0 : Int)) - (Znth j (Znth (i + 1) table __default) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((Znth i table __default))) = n) ”
  &&  (((row_ptr + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i row_ptr j (0 : Int) n (Znth i table __default))
  ** (intArray.full piles n xs)
  ** (SGRest dp n i row_ptr table)
  ** (((dp + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))

noncomputable def stone_game_partial_solve_wit_9 : Prop :=
  forall (xs : (List Int)) (piles : Int) (n : Int) (dp : Int) (table : (List (List Int))) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 500)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (SGPiles xs)) (PreH5 : (SGShape table n)) (PreH6 : (SGBounded table n)) (PreH7 : (((@Zlength (List Int)) (table)) = n)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n))) (PreH9 : (SGOuter xs table n (-1))) (PreH10 : (((@Zlength Int) ((Znth (0 : Int) table __default))) = n)) ,
  (intArray.full piles n xs)
  ** (SGRest dp n (0 : Int) row_ptr table)
  ** (((dp + ((0 : Int) * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr n (Znth (0 : Int) table __default))
|--
  “ (2 <= n) ” &&
  “ (n <= 500) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (SGPiles xs) ” &&
  “ (SGShape table n) ” &&
  “ (SGBounded table n) ” &&
  “ (((@Zlength (List Int)) (table)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r table __default))) = n)) ” &&
  “ (SGOuter xs table n (-1)) ” &&
  “ (((@Zlength Int) ((Znth (0 : Int) table __default))) = n) ”
  &&  (((row_ptr + ((n - 1) * sizeof(INT)))) # Int |-> ((Znth (n - 1) (Znth (0 : Int) table __default) (0 : Int))))
  ** (intArray.missing_i row_ptr (n - 1) (0 : Int) n (Znth (0 : Int) table __default))
  ** (intArray.full piles n xs)
  ** (SGRest dp n (0 : Int) row_ptr table)
  ** (((dp + ((0 : Int) * sizeof(PTR)))) # Ptr |-> (row_ptr))


structure VC_Correct : Type where
  proof_of_stone_game_safety_wit_1 : stone_game_safety_wit_1
  proof_of_stone_game_safety_wit_2 : stone_game_safety_wit_2
  proof_of_stone_game_safety_wit_3 : stone_game_safety_wit_3
  proof_of_stone_game_safety_wit_4 : stone_game_safety_wit_4
  proof_of_stone_game_safety_wit_5 : stone_game_safety_wit_5
  proof_of_stone_game_safety_wit_7 : stone_game_safety_wit_7
  proof_of_stone_game_safety_wit_8 : stone_game_safety_wit_8
  proof_of_stone_game_safety_wit_10 : stone_game_safety_wit_10
  proof_of_stone_game_safety_wit_11 : stone_game_safety_wit_11
  proof_of_stone_game_safety_wit_12 : stone_game_safety_wit_12
  proof_of_stone_game_safety_wit_13 : stone_game_safety_wit_13
  proof_of_stone_game_safety_wit_14 : stone_game_safety_wit_14
  proof_of_stone_game_safety_wit_15 : stone_game_safety_wit_15
  proof_of_stone_game_safety_wit_16 : stone_game_safety_wit_16
  proof_of_stone_game_safety_wit_17 : stone_game_safety_wit_17
  proof_of_stone_game_safety_wit_18 : stone_game_safety_wit_18
  proof_of_stone_game_partial_solve_wit_1 : stone_game_partial_solve_wit_1
  proof_of_stone_game_partial_solve_wit_2 : stone_game_partial_solve_wit_2
  proof_of_stone_game_partial_solve_wit_3 : stone_game_partial_solve_wit_3
  proof_of_stone_game_partial_solve_wit_4 : stone_game_partial_solve_wit_4
  proof_of_stone_game_partial_solve_wit_5 : stone_game_partial_solve_wit_5
  proof_of_stone_game_partial_solve_wit_6 : stone_game_partial_solve_wit_6
  proof_of_stone_game_partial_solve_wit_7 : stone_game_partial_solve_wit_7
  proof_of_stone_game_partial_solve_wit_8 : stone_game_partial_solve_wit_8
  proof_of_stone_game_partial_solve_wit_9 : stone_game_partial_solve_wit_9
  proof_of_stone_game_safety_wit_6 : stone_game_safety_wit_6
  proof_of_stone_game_safety_wit_9 : stone_game_safety_wit_9
  proof_of_stone_game_entail_wit_1 : stone_game_entail_wit_1
  proof_of_stone_game_entail_wit_2 : stone_game_entail_wit_2
  proof_of_stone_game_entail_wit_3 : stone_game_entail_wit_3
  proof_of_stone_game_entail_wit_4 : stone_game_entail_wit_4
  proof_of_stone_game_entail_wit_5 : stone_game_entail_wit_5
  proof_of_stone_game_entail_wit_6_1 : stone_game_entail_wit_6_1
  proof_of_stone_game_entail_wit_6_2 : stone_game_entail_wit_6_2
  proof_of_stone_game_entail_wit_7 : stone_game_entail_wit_7
  proof_of_stone_game_entail_wit_8 : stone_game_entail_wit_8
  proof_of_stone_game_return_wit_1 : stone_game_return_wit_1
  proof_of_stone_game_return_wit_2 : stone_game_return_wit_2

end SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal
