import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.rod_cutting.rod_cutting_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.rod_cutting.rod_cutting_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.rod_cutting.rod_cutting_lib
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

noncomputable def rod_cutting_safety_wit_1 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (price_l)) = (n + 1))) (PreH4 : ((Znth (0 : Int) price_l (0 : Int)) = (0 : Int))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "revenue" ) ) 1001)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full price (n + 1) price_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def rod_cutting_safety_wit_2 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (price_l)) = (n + 1))) (PreH4 : ((Znth (0 : Int) price_l (0 : Int)) = (0 : Int))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "revenue" ) ) 1001)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full price (n + 1) price_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def rod_cutting_safety_wit_3 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (price_l)) = (n + 1))) (PreH4 : ((Znth (0 : Int) price_l (0 : Int)) = (0 : Int))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) ,
  (((( &( "revenue" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "revenue" ) ) 1 1001)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full price (n + 1) price_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def rod_cutting_safety_wit_4 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= (n + 1))) (PreH7 : (RodCutRevenueTable price_l revenue_l j)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  ((( &( "best" ) )) # Int |->_)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full price (n + 1) price_l)
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def rod_cutting_safety_wit_5 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= (n + 1))) (PreH7 : (RodCutRevenueTable price_l revenue_l j)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full price (n + 1) price_l)
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def rod_cutting_safety_wit_6 : Prop :=
  (
forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (i <= j)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (j + 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= (j * 1000000))) (PreH11 : (RodCutRevenueTable price_l revenue_l j)) (PreH12 : (RodCutScanBest price_l revenue_l j i best)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.full price (n + 1) price_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ (((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int)))) ”
) ∨
(
forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (i <= j)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (j + 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= (j * 1000000))) (PreH11 : (RodCutRevenueTable price_l revenue_l j)) (PreH12 : (RodCutScanBest price_l revenue_l j i best)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.full price (n + 1) price_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ (((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int)))) ”
)

noncomputable def rod_cutting_safety_wit_6_split_goal_1 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (i <= j)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (j + 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= (j * 1000000))) (PreH11 : (RodCutRevenueTable price_l revenue_l j)) (PreH12 : (RodCutScanBest price_l revenue_l j i best)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.full price (n + 1) price_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ (((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))) <= INT_MAX) ”

noncomputable def rod_cutting_safety_wit_6_split_goal_2 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (i <= j)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (j + 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= (j * 1000000))) (PreH11 : (RodCutRevenueTable price_l revenue_l j)) (PreH12 : (RodCutScanBest price_l revenue_l j i best)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.full price (n + 1) price_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ ((INT_MIN) <= ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int)))) ”

noncomputable def rod_cutting_safety_wit_7 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (i <= j)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (j + 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= (j * 1000000))) (PreH11 : (RodCutRevenueTable price_l revenue_l j)) (PreH12 : (RodCutScanBest price_l revenue_l j i best)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.full price (n + 1) price_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ ((j - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - i)) ”

noncomputable def rod_cutting_safety_wit_8 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (best < ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))))) (PreH2 : (i <= j)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (1 <= i)) (PreH9 : (i <= (j + 1))) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= (j * 1000000))) (PreH12 : (RodCutRevenueTable price_l revenue_l j)) (PreH13 : (RodCutScanBest price_l revenue_l j i best)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.full price (n + 1) price_l)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int)))))
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def rod_cutting_safety_wit_9 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (best < ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))))) (PreH2 : (i <= j)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (1 <= i)) (PreH9 : (i <= (j + 1))) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= (j * 1000000))) (PreH12 : (RodCutRevenueTable price_l revenue_l j)) (PreH13 : (RodCutScanBest price_l revenue_l j i best)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.full price (n + 1) price_l)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int)))))
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def rod_cutting_safety_wit_10 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (best >= ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))))) (PreH2 : (i <= j)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (1 <= i)) (PreH9 : (i <= (j + 1))) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= (j * 1000000))) (PreH12 : (RodCutRevenueTable price_l revenue_l j)) (PreH13 : (RodCutScanBest price_l revenue_l j i best)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.full price (n + 1) price_l)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def rod_cutting_safety_wit_11 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (best >= ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))))) (PreH2 : (i <= j)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (1 <= i)) (PreH9 : (i <= (j + 1))) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= (j * 1000000))) (PreH12 : (RodCutRevenueTable price_l revenue_l j)) (PreH13 : (RodCutScanBest price_l revenue_l j i best)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.full price (n + 1) price_l)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def rod_cutting_safety_wit_12 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (i > j)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (j + 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= (j * 1000000))) (PreH11 : (RodCutRevenueTable price_l revenue_l j)) (PreH12 : (RodCutScanBest price_l revenue_l j i best)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) (j + 1) (revenue_l ++ (best :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "revenue" ) ) (j + 1) 1001)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full price (n + 1) price_l)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def rod_cutting_safety_wit_13 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (i > j)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (j + 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= (j * 1000000))) (PreH11 : (RodCutRevenueTable price_l revenue_l j)) (PreH12 : (RodCutScanBest price_l revenue_l j i best)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) (j + 1) (revenue_l ++ (best :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "revenue" ) ) (j + 1) 1001)
  ** ((( &( "price" ) )) # Ptr |-> (price))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full price (n + 1) price_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def rod_cutting_entail_wit_1 : Prop :=
  (
forall (price_l : (List Int)) (price : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (price_l)) = (n + 1))) (PreH4 : ((Znth (0 : Int) price_l (0 : Int)) = (0 : Int))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) ,
  (((( &( "revenue" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "revenue" ) ) 1 1001)
  ** (intArray.full price (n + 1) price_l)
|--
  EX revenue_l : (List Int),
  “ (n <= 1000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (RodCutRevenueTable price_l revenue_l 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000)))) ”
  &&  (intArray.full price (n + 1) price_l)
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) 1 revenue_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) 1 1001)
) ∨
(
forall (price_l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= INT_MAX)) (PreH2 : ((0 : Int) >= INT_MIN)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (price_l)) = (n + 1))) (PreH6 : ((Znth (0 : Int) price_l (0 : Int)) = (0 : Int))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) ,
  (((( &( "revenue" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
|--
  EX revenue_l : (List Int),
  “ (n <= 1000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (RodCutRevenueTable price_l revenue_l 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000)))) ”
  &&  (intArray.seg ( &( "revenue" ) ) (0 : Int) 1 revenue_l)
)

noncomputable def rod_cutting_entail_wit_2 : Prop :=
  (
forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= (n + 1))) (PreH7 : (RodCutRevenueTable price_l revenue_l j)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.full price (n + 1) price_l)
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  EX revenue_l_2 : (List Int),
  “ (n <= 1000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (j * 1000000)) ” &&
  “ (RodCutRevenueTable price_l revenue_l_2 j) ” &&
  “ (RodCutScanBest price_l revenue_l_2 j 1 (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l_2 (0 : Int))) ∧ ((Znth k revenue_l_2 (0 : Int)) <= (k * 1000000)))) ”
  &&  (intArray.full price (n + 1) price_l)
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l_2)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
) ∨
(
forall (price_l : (List Int)) (n : Int) (revenue_l : (List Int)) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= (n + 1))) (PreH7 : (RodCutRevenueTable price_l revenue_l j)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  TT && emp 
|--
  “ (RodCutScanBest price_l revenue_l j 1 (0 : Int)) ”
  &&  emp
)

noncomputable def rod_cutting_entail_wit_2_split_goal_1 : Prop :=
  forall (price_l : (List Int)) (n : Int) (revenue_l : (List Int)) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= (n + 1))) (PreH7 : (RodCutRevenueTable price_l revenue_l j)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (RodCutScanBest price_l revenue_l j 1 (0 : Int))

noncomputable def rod_cutting_entail_wit_3_1 : Prop :=
  (
forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (best < ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))))) (PreH2 : (i <= j)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (1 <= i)) (PreH9 : (i <= (j + 1))) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= (j * 1000000))) (PreH12 : (RodCutRevenueTable price_l revenue_l j)) (PreH13 : (RodCutScanBest price_l revenue_l j i best)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.full price (n + 1) price_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  EX revenue_l_2 : (List Int),
  “ (n <= 1000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((0 : Int) <= ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int)))) ” &&
  “ (((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))) <= (j * 1000000)) ” &&
  “ (RodCutRevenueTable price_l revenue_l_2 j) ” &&
  “ (RodCutScanBest price_l revenue_l_2 j (i + 1) ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l_2 (0 : Int))) ∧ ((Znth k revenue_l_2 (0 : Int)) <= (k * 1000000)))) ”
  &&  (intArray.full price (n + 1) price_l)
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l_2)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
) ∨
(
forall (price_l : (List Int)) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (best < ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))))) (PreH2 : (i <= j)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (1 <= i)) (PreH9 : (i <= (j + 1))) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= (j * 1000000))) (PreH12 : (RodCutRevenueTable price_l revenue_l j)) (PreH13 : (RodCutScanBest price_l revenue_l j i best)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  TT && emp 
|--
  “ (RodCutScanBest price_l revenue_l j (i + 1) ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int)))) ” &&
  “ (((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))) <= (j * 1000000)) ”
  &&  emp
)

noncomputable def rod_cutting_entail_wit_3_1_split_goal_1 : Prop :=
  forall (price_l : (List Int)) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (best < ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))))) (PreH2 : (i <= j)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (1 <= i)) (PreH9 : (i <= (j + 1))) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= (j * 1000000))) (PreH12 : (RodCutRevenueTable price_l revenue_l j)) (PreH13 : (RodCutScanBest price_l revenue_l j i best)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (RodCutScanBest price_l revenue_l j (i + 1) ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))))

noncomputable def rod_cutting_entail_wit_3_1_split_goal_2 : Prop :=
  forall (price_l : (List Int)) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (best < ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))))) (PreH2 : (i <= j)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (1 <= i)) (PreH9 : (i <= (j + 1))) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= (j * 1000000))) (PreH12 : (RodCutRevenueTable price_l revenue_l j)) (PreH13 : (RodCutScanBest price_l revenue_l j i best)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))) <= (j * 1000000))

noncomputable def rod_cutting_entail_wit_3_2 : Prop :=
  (
forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (best >= ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))))) (PreH2 : (i <= j)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (1 <= i)) (PreH9 : (i <= (j + 1))) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= (j * 1000000))) (PreH12 : (RodCutRevenueTable price_l revenue_l j)) (PreH13 : (RodCutScanBest price_l revenue_l j i best)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.full price (n + 1) price_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  EX revenue_l_2 : (List Int),
  “ (n <= 1000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= (j * 1000000)) ” &&
  “ (RodCutRevenueTable price_l revenue_l_2 j) ” &&
  “ (RodCutScanBest price_l revenue_l_2 j (i + 1) best) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l_2 (0 : Int))) ∧ ((Znth k revenue_l_2 (0 : Int)) <= (k * 1000000)))) ”
  &&  (intArray.full price (n + 1) price_l)
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l_2)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
) ∨
(
forall (price_l : (List Int)) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (best >= ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))))) (PreH2 : (i <= j)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (1 <= i)) (PreH9 : (i <= (j + 1))) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= (j * 1000000))) (PreH12 : (RodCutRevenueTable price_l revenue_l j)) (PreH13 : (RodCutScanBest price_l revenue_l j i best)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  TT && emp 
|--
  “ (RodCutScanBest price_l revenue_l j (i + 1) best) ”
  &&  emp
)

noncomputable def rod_cutting_entail_wit_3_2_split_goal_1 : Prop :=
  forall (price_l : (List Int)) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (best >= ((Znth i price_l (0 : Int)) + (Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))))) (PreH2 : (i <= j)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (1 <= i)) (PreH9 : (i <= (j + 1))) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= (j * 1000000))) (PreH12 : (RodCutRevenueTable price_l revenue_l j)) (PreH13 : (RodCutScanBest price_l revenue_l j i best)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (RodCutScanBest price_l revenue_l j (i + 1) best)

noncomputable def rod_cutting_entail_wit_4 : Prop :=
  (
forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (i > j)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (j + 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= (j * 1000000))) (PreH11 : (RodCutRevenueTable price_l revenue_l j)) (PreH12 : (RodCutScanBest price_l revenue_l j i best)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) (j + 1) (revenue_l ++ (best :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "revenue" ) ) (j + 1) 1001)
  ** (intArray.full price (n + 1) price_l)
|--
  EX revenue_l_2 : (List Int),
  “ (n <= 1000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ (RodCutRevenueTable price_l revenue_l_2 (j + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (j + 1))) -> (((0 : Int) <= (Znth k revenue_l_2 (0 : Int))) ∧ ((Znth k revenue_l_2 (0 : Int)) <= (k * 1000000)))) ”
  &&  (intArray.full price (n + 1) price_l)
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) (j + 1) revenue_l_2)
  ** (intArray.undef_seg ( &( "revenue" ) ) (j + 1) 1001)
) ∨
(
forall (price_l : (List Int)) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (i > j)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (j + 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= (j * 1000000))) (PreH11 : (RodCutRevenueTable price_l revenue_l j)) (PreH12 : (RodCutScanBest price_l revenue_l j i best)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (j + 1))) -> (((0 : Int) <= (Znth k (revenue_l ++ (best :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (revenue_l ++ (best :: (@List.nil Int))) (0 : Int)) <= (k * 1000000)))) ” &&
  “ (RodCutRevenueTable price_l (revenue_l ++ (best :: (@List.nil Int))) (j + 1)) ”
  &&  emp
)

noncomputable def rod_cutting_entail_wit_4_split_goal_1 : Prop :=
  forall (price_l : (List Int)) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (i > j)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (j + 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= (j * 1000000))) (PreH11 : (RodCutRevenueTable price_l revenue_l j)) (PreH12 : (RodCutScanBest price_l revenue_l j i best)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (j + 1))) -> (((0 : Int) <= (Znth k (revenue_l ++ (best :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (revenue_l ++ (best :: (@List.nil Int))) (0 : Int)) <= (k * 1000000))))

noncomputable def rod_cutting_entail_wit_4_split_goal_2 : Prop :=
  forall (price_l : (List Int)) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (i > j)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (j + 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= (j * 1000000))) (PreH11 : (RodCutRevenueTable price_l revenue_l j)) (PreH12 : (RodCutScanBest price_l revenue_l j i best)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (RodCutRevenueTable price_l (revenue_l ++ (best :: (@List.nil Int))) (j + 1))

noncomputable def rod_cutting_entail_wit_5 : Prop :=
  (
forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= (n + 1))) (PreH7 : (RodCutRevenueTable price_l revenue_l j)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.full price (n + 1) price_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ (j = (n + 1)) ” &&
  “ (RodCutOptimalRevenue price_l n (Znth (n - (0 : Int)) revenue_l (0 : Int))) ”
  &&  (intArray.full price (n + 1) price_l)
  ** (intArray.undef_full ( &( "revenue" ) ) 1001)
) ∨
(
forall (price_l : (List Int)) (n : Int) (revenue_l : (List Int)) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= (n + 1))) (PreH7 : (RodCutRevenueTable price_l revenue_l j)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ (RodCutOptimalRevenue price_l n (Znth (n - (0 : Int)) revenue_l (0 : Int))) ”
  &&  (intArray.undef_full ( &( "revenue" ) ) 1001)
)

noncomputable def rod_cutting_entail_wit_5_split_goal_1 : Prop :=
  forall (price_l : (List Int)) (n : Int) (revenue_l : (List Int)) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= (n + 1))) (PreH7 : (RodCutRevenueTable price_l revenue_l j)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ (RodCutOptimalRevenue price_l n (Znth (n - (0 : Int)) revenue_l (0 : Int))) ”

noncomputable def rod_cutting_entail_wit_5_split_goal_spatial : Prop :=
  forall (price_l : (List Int)) (n : Int) (revenue_l : (List Int)) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= (n + 1))) (PreH7 : (RodCutRevenueTable price_l revenue_l j)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  (intArray.undef_full ( &( "revenue" ) ) 1001)

noncomputable def rod_cutting_return_wit_1 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (j : Int) (result : Int) ,
forall (PreH1 : (j = (n + 1))) (PreH2 : (RodCutOptimalRevenue price_l n result)) ,
  (intArray.full price (n + 1) price_l)
|--
  “ (RodCutOptimalRevenue price_l n result) ”
  &&  (intArray.full price (n + 1) price_l)

noncomputable def rod_cutting_partial_solve_wit_1 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (price_l)) = (n + 1))) (PreH4 : ((Znth (0 : Int) price_l (0 : Int)) = (0 : Int))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) ,
  (intArray.undef_full ( &( "revenue" ) ) 1001)
  ** (intArray.full price (n + 1) price_l)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (price_l)) = (n + 1)) ” &&
  “ ((Znth (0 : Int) price_l (0 : Int)) = (0 : Int)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l) ”
  &&  (((( &( "revenue" ) ) + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "revenue" ) ) 1 1001)
  ** (intArray.full price (n + 1) price_l)

noncomputable def rod_cutting_partial_solve_wit_2 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (i <= j)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (j + 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= (j * 1000000))) (PreH11 : (RodCutRevenueTable price_l revenue_l j)) (PreH12 : (RodCutScanBest price_l revenue_l j i best)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.full price (n + 1) price_l)
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ (i <= j) ” &&
  “ (n <= 1000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (1 <= i) ” &&
  “ (i <= (j + 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= (j * 1000000)) ” &&
  “ (RodCutRevenueTable price_l revenue_l j) ” &&
  “ (RodCutScanBest price_l revenue_l j i best) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000)))) ”
  &&  (((price + (i * sizeof(INT)))) # Int |-> ((Znth i price_l (0 : Int))))
  ** (intArray.missing_i price i (0 : Int) (n + 1) price_l)
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)

noncomputable def rod_cutting_partial_solve_wit_3 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (i <= j)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (j + 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= (j * 1000000))) (PreH11 : (RodCutRevenueTable price_l revenue_l j)) (PreH12 : (RodCutScanBest price_l revenue_l j i best)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.full price (n + 1) price_l)
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ (i <= j) ” &&
  “ (n <= 1000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (1 <= i) ” &&
  “ (i <= (j + 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= (j * 1000000)) ” &&
  “ (RodCutRevenueTable price_l revenue_l j) ” &&
  “ (RodCutScanBest price_l revenue_l j i best) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000)))) ”
  &&  (((( &( "revenue" ) ) + ((j - i) * sizeof(INT)))) # Int |-> ((Znth ((j - i) - (0 : Int)) revenue_l (0 : Int))))
  ** (intArray.missing_i ( &( "revenue" ) ) (j - i) (0 : Int) j revenue_l)
  ** (intArray.full price (n + 1) price_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)

noncomputable def rod_cutting_partial_solve_wit_4 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) (i : Int) (best : Int) ,
forall (PreH1 : (i > j)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (j + 1))) (PreH9 : ((0 : Int) <= best)) (PreH10 : (best <= (j * 1000000))) (PreH11 : (RodCutRevenueTable price_l revenue_l j)) (PreH12 : (RodCutScanBest price_l revenue_l j i best)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.full price (n + 1) price_l)
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ (i > j) ” &&
  “ (n <= 1000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (1 <= i) ” &&
  “ (i <= (j + 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= (j * 1000000)) ” &&
  “ (RodCutRevenueTable price_l revenue_l j) ” &&
  “ (RodCutScanBest price_l revenue_l j i best) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000)))) ”
  &&  (((( &( "revenue" ) ) + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "revenue" ) ) (j + 1) 1001)
  ** (intArray.full price (n + 1) price_l)
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)

noncomputable def rod_cutting_partial_solve_wit_5 : Prop :=
  forall (price_l : (List Int)) (price : Int) (n : Int) (revenue_l : (List Int)) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l)) (PreH5 : (1 <= j)) (PreH6 : (j <= (n + 1))) (PreH7 : (RodCutRevenueTable price_l revenue_l j)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000))))) ,
  (intArray.full price (n + 1) price_l)
  ** (intArray.seg ( &( "revenue" ) ) (0 : Int) j revenue_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)
|--
  “ (j > n) ” &&
  “ (n <= 1000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) price_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) price_l) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (RodCutRevenueTable price_l revenue_l j) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> (((0 : Int) <= (Znth k revenue_l (0 : Int))) ∧ ((Znth k revenue_l (0 : Int)) <= (k * 1000000)))) ”
  &&  (((( &( "revenue" ) ) + (n * sizeof(INT)))) # Int |-> ((Znth (n - (0 : Int)) revenue_l (0 : Int))))
  ** (intArray.missing_i ( &( "revenue" ) ) n (0 : Int) j revenue_l)
  ** (intArray.full price (n + 1) price_l)
  ** (intArray.undef_seg ( &( "revenue" ) ) j 1001)


structure VC_Correct : Type where
  proof_of_rod_cutting_safety_wit_1 : rod_cutting_safety_wit_1
  proof_of_rod_cutting_safety_wit_2 : rod_cutting_safety_wit_2
  proof_of_rod_cutting_safety_wit_3 : rod_cutting_safety_wit_3
  proof_of_rod_cutting_safety_wit_4 : rod_cutting_safety_wit_4
  proof_of_rod_cutting_safety_wit_5 : rod_cutting_safety_wit_5
  proof_of_rod_cutting_safety_wit_7 : rod_cutting_safety_wit_7
  proof_of_rod_cutting_safety_wit_8 : rod_cutting_safety_wit_8
  proof_of_rod_cutting_safety_wit_9 : rod_cutting_safety_wit_9
  proof_of_rod_cutting_safety_wit_10 : rod_cutting_safety_wit_10
  proof_of_rod_cutting_safety_wit_11 : rod_cutting_safety_wit_11
  proof_of_rod_cutting_safety_wit_12 : rod_cutting_safety_wit_12
  proof_of_rod_cutting_safety_wit_13 : rod_cutting_safety_wit_13
  proof_of_rod_cutting_return_wit_1 : rod_cutting_return_wit_1
  proof_of_rod_cutting_partial_solve_wit_1 : rod_cutting_partial_solve_wit_1
  proof_of_rod_cutting_partial_solve_wit_2 : rod_cutting_partial_solve_wit_2
  proof_of_rod_cutting_partial_solve_wit_3 : rod_cutting_partial_solve_wit_3
  proof_of_rod_cutting_partial_solve_wit_4 : rod_cutting_partial_solve_wit_4
  proof_of_rod_cutting_partial_solve_wit_5 : rod_cutting_partial_solve_wit_5
  proof_of_rod_cutting_safety_wit_6 : rod_cutting_safety_wit_6
  proof_of_rod_cutting_entail_wit_1 : rod_cutting_entail_wit_1
  proof_of_rod_cutting_entail_wit_2 : rod_cutting_entail_wit_2
  proof_of_rod_cutting_entail_wit_3_1 : rod_cutting_entail_wit_3_1
  proof_of_rod_cutting_entail_wit_3_2 : rod_cutting_entail_wit_3_2
  proof_of_rod_cutting_entail_wit_4 : rod_cutting_entail_wit_4
  proof_of_rod_cutting_entail_wit_5 : rod_cutting_entail_wit_5

end SimpleC.EE.LLM_bench.Algorithms.rod_cutting.rod_cutting_goal
