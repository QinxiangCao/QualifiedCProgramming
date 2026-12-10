import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.merging_stones.merging_stones_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.merging_stones.merging_stones_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.merging_stones.merging_stones_lib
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

noncomputable def mergingStones_safety_wit_1 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (((@Zlength Int) (stones_l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) ,
  ((( &( "k" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "dp" ) ) 64)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full stones n stones_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_2 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (dp_flat : (List Int)) (k : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k <= (n * n))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (((@Zlength Int) (stones_l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) ,
  ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full stones n stones_l)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) k dp_flat)
  ** (intArray.undef_seg ( &( "dp" ) ) k 64)
|--
  “ ((n * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n * n)) ”

noncomputable def mergingStones_safety_wit_3 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (dp_flat : (List Int)) (k : Int) ,
forall (PreH1 : (k < (n * n))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= (n * n))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Int) (stones_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) ,
  ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full stones n stones_l)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) k dp_flat)
  ** (intArray.undef_seg ( &( "dp" ) ) k 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_4 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (dp_flat : (List Int)) (k : Int) ,
forall (PreH1 : (k < (n * n))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= (n * n))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Int) (stones_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (k + 1) (dp_flat ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (k + 1) 64)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full stones n stones_l)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def mergingStones_safety_wit_5 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (dp_flat : (List Int)) (k : Int) ,
forall (PreH1 : (k < (n * n))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= (n * n))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Int) (stones_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (k + 1) (dp_flat ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (k + 1) 64)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full stones n stones_l)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mergingStones_safety_wit_6 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (dp_flat : (List Int)) (k : Int) ,
forall (PreH1 : (k >= (n * n))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= (n * n))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Int) (stones_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) ,
  ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full stones n stones_l)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) k dp_flat)
  ** (intArray.undef_seg ( &( "dp" ) ) k 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_7 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (dp_flat : (List Int)) (k : Int) ,
forall (PreH1 : (k >= (n * n))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= (n * n))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Int) (stones_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) ,
  ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full stones n stones_l)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) k dp_flat)
  ** (intArray.undef_seg ( &( "dp" ) ) k 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_8 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (dp_flat : (List Int)) (k : Int) ,
forall (PreH1 : (k >= (n * n))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= (n * n))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Int) (stones_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (((( &( "prefix" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "prefix" ) ) 1 9)
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) k dp_flat)
  ** (intArray.undef_seg ( &( "dp" ) ) k 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_9 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "prefix" ) ) (0 : Int) (i + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (i + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def mergingStones_safety_wit_10 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "prefix" ) ) (0 : Int) (i + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (i + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mergingStones_safety_wit_11 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "prefix" ) ) (0 : Int) (i + 1) prefix_l)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "prefix" ) ) (i + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (((Znth (i - (0 : Int)) prefix_l (0 : Int)) + (Znth i stones_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (i - (0 : Int)) prefix_l (0 : Int)) + (Znth i stones_l (0 : Int)))) ”
) ∨
(
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "prefix" ) ) (0 : Int) (i + 1) prefix_l)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "prefix" ) ) (i + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (((Znth (i - (0 : Int)) prefix_l (0 : Int)) + (Znth i stones_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (i - (0 : Int)) prefix_l (0 : Int)) + (Znth i stones_l (0 : Int)))) ”
)

noncomputable def mergingStones_safety_wit_11_split_goal_1 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "prefix" ) ) (0 : Int) (i + 1) prefix_l)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "prefix" ) ) (i + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (((Znth (i - (0 : Int)) prefix_l (0 : Int)) + (Znth i stones_l (0 : Int))) <= INT_MAX) ”

noncomputable def mergingStones_safety_wit_11_split_goal_2 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "prefix" ) ) (0 : Int) (i + 1) prefix_l)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "prefix" ) ) (i + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((INT_MIN) <= ((Znth (i - (0 : Int)) prefix_l (0 : Int)) + (Znth i stones_l (0 : Int)))) ”

noncomputable def mergingStones_safety_wit_12 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  (intArray.seg ( &( "prefix" ) ) (0 : Int) ((i + 1) + 1) (prefix_l ++ (((Znth (i - (0 : Int)) prefix_l (0 : Int)) + (Znth i stones_l (0 : Int))) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "prefix" ) ) ((i + 1) + 1) (n + 1))
  ** (intArray.full stones n stones_l)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def mergingStones_safety_wit_13 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  (intArray.seg ( &( "prefix" ) ) (0 : Int) ((i + 1) + 1) (prefix_l ++ (((Znth (i - (0 : Int)) prefix_l (0 : Int)) + (Znth i stones_l (0 : Int))) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "prefix" ) ) ((i + 1) + 1) (n + 1))
  ** (intArray.full stones n stones_l)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mergingStones_safety_wit_14 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  ((( &( "row" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "prefix" ) ) (0 : Int) (i + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (i + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_15 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) ,
forall (PreH1 : (row < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row)) ,
  ((( &( "col" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "row" ) )) # Int |-> (row))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_16 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) (col : Int) ,
forall (PreH1 : (col < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row < n)) (PreH10 : ((0 : Int) <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col)) ,
  ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "row" ) )) # Int |-> (row))
  ** ((( &( "col" ) )) # Int |-> (col))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((row * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (row * n)) ”

noncomputable def mergingStones_safety_wit_17 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) (col : Int) ,
forall (PreH1 : (col < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row < n)) (PreH10 : ((0 : Int) <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col)) ,
  ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "row" ) )) # Int |-> (row))
  ** ((( &( "col" ) )) # Int |-> (col))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_18 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) (col : Int) ,
forall (PreH1 : (col < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row < n)) (PreH10 : ((0 : Int) <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col)) ,
  ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "row" ) )) # Int |-> (row))
  ** ((( &( "col" ) )) # Int |-> (col))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_19 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) (col : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (col < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row < n)) (PreH10 : ((0 : Int) <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col)) ,
  (((( &( "dp" ) ) + (((row * n) + col) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.missing_i (( &( "dp" ) ) + ((row * n) * sizeof(INT))) col (0 : Int) n (Znth row dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) row (0 : Int) n n dp_l)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "row" ) )) # Int |-> (row))
  ** ((( &( "col" ) )) # Int |-> (col))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((col + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (col + 1)) ”

noncomputable def mergingStones_safety_wit_20 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) (col : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (col < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row < n)) (PreH10 : ((0 : Int) <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col)) ,
  (((( &( "dp" ) ) + (((row * n) + col) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.missing_i (( &( "dp" ) ) + ((row * n) * sizeof(INT))) col (0 : Int) n (Znth row dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) row (0 : Int) n n dp_l)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "row" ) )) # Int |-> (row))
  ** ((( &( "col" ) )) # Int |-> (col))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mergingStones_safety_wit_21 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) (col : Int) ,
forall (PreH1 : (col >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row < n)) (PreH10 : ((0 : Int) <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col)) ,
  ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "row" ) )) # Int |-> (row))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((row + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (row + 1)) ”

noncomputable def mergingStones_safety_wit_22 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) (col : Int) ,
forall (PreH1 : (col >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row < n)) (PreH10 : ((0 : Int) <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col)) ,
  ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "row" ) )) # Int |-> (row))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mergingStones_safety_wit_23 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) ,
forall (PreH1 : (row >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row)) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def mergingStones_safety_wit_24 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) ,
forall (PreH1 : (len <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (StoneLenDone stones_l dp_l n len)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_25 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH5 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH6 : (StonePrefixDone stones_l prefix_l n)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= ((n - len) + 1))) (PreH11 : (StoneLeftProgress stones_l dp_l n len left)) ,
  ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((left + len) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + len)) ”

noncomputable def mergingStones_safety_wit_26 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (((left + len) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left + len) - 1)) ”

noncomputable def mergingStones_safety_wit_27 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((left + len) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + len)) ”

noncomputable def mergingStones_safety_wit_28 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mergingStones_safety_wit_29 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** ((( &( "interval_sum" ) )) # Int |->_)
  ** ((( &( "right" ) )) # Int |-> (((left + len) - 1)))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full stones n stones_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int)))) ”
) ∨
(
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** ((( &( "interval_sum" ) )) # Int |->_)
  ** ((( &( "right" ) )) # Int |-> (((left + len) - 1)))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full stones n stones_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int)))) ”
)

noncomputable def mergingStones_safety_wit_29_split_goal_1 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** ((( &( "interval_sum" ) )) # Int |->_)
  ** ((( &( "right" ) )) # Int |-> (((left + len) - 1)))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full stones n stones_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int))) <= INT_MAX) ”

noncomputable def mergingStones_safety_wit_29_split_goal_2 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** ((( &( "interval_sum" ) )) # Int |->_)
  ** ((( &( "right" ) )) # Int |-> (((left + len) - 1)))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full stones n stones_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((INT_MIN) <= ((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int)))) ”

noncomputable def mergingStones_safety_wit_30 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  ((( &( "interval_sum" ) )) # Int |->_)
  ** ((( &( "right" ) )) # Int |-> (((left + len) - 1)))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((((left + len) - 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((left + len) - 1) + 1)) ”

noncomputable def mergingStones_safety_wit_31 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  ((( &( "interval_sum" ) )) # Int |->_)
  ** ((( &( "right" ) )) # Int |-> (((left + len) - 1)))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mergingStones_safety_wit_32 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  ((( &( "best" ) )) # Int |->_)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** ((( &( "interval_sum" ) )) # Int |-> (((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int)))))
  ** ((( &( "right" ) )) # Int |-> (((left + len) - 1)))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full stones n stones_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (1000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000) ”

noncomputable def mergingStones_safety_wit_33 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) ,
  ((( &( "left_value" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((left * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left * n)) ”

noncomputable def mergingStones_safety_wit_34 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) ,
  ((( &( "left_value" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_35 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH5 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH6 : (StonePrefixDone stones_l prefix_l n)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((left + len) <= n)) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  ((( &( "right_value" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "left_value" ) )) # Int |-> (left_value))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (((split + 1) * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((split + 1) * n)) ”

noncomputable def mergingStones_safety_wit_36 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH5 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH6 : (StonePrefixDone stones_l prefix_l n)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((left + len) <= n)) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  ((( &( "right_value" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "left_value" ) )) # Int |-> (left_value))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((split + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (split + 1)) ”

noncomputable def mergingStones_safety_wit_37 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH5 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH6 : (StonePrefixDone stones_l prefix_l n)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((left + len) <= n)) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  ((( &( "right_value" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "left_value" ) )) # Int |-> (left_value))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_38 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH5 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH6 : (StonePrefixDone stones_l prefix_l n)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((left + len) <= n)) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  ((( &( "right_value" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "left_value" ) )) # Int |-> (left_value))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mergingStones_safety_wit_39 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH5 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH6 : (StonePrefixDone stones_l prefix_l n)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((left + len) <= n)) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** ((( &( "right_value" ) )) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "left_value" ) )) # Int |-> (left_value))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum)) ”
) ∨
(
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH5 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH6 : (StonePrefixDone stones_l prefix_l n)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((left + len) <= n)) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** ((( &( "right_value" ) )) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "left_value" ) )) # Int |-> (left_value))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum)) ”
)

noncomputable def mergingStones_safety_wit_39_split_goal_1 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH5 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH6 : (StonePrefixDone stones_l prefix_l n)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((left + len) <= n)) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** ((( &( "right_value" ) )) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "left_value" ) )) # Int |-> (left_value))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum) <= INT_MAX) ”

noncomputable def mergingStones_safety_wit_39_split_goal_2 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH5 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH6 : (StonePrefixDone stones_l prefix_l n)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((left + len) <= n)) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** ((( &( "right_value" ) )) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "left_value" ) )) # Int |-> (left_value))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((INT_MIN) <= ((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum)) ”

noncomputable def mergingStones_safety_wit_40 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH5 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH6 : (StonePrefixDone stones_l prefix_l n)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((left + len) <= n)) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** ((( &( "right_value" ) )) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "left_value" ) )) # Int |-> (left_value))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int))))) ”
) ∨
(
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH5 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH6 : (StonePrefixDone stones_l prefix_l n)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((left + len) <= n)) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** ((( &( "right_value" ) )) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "left_value" ) )) # Int |-> (left_value))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int))))) ”
)

noncomputable def mergingStones_safety_wit_40_split_goal_1 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH5 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH6 : (StonePrefixDone stones_l prefix_l n)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((left + len) <= n)) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** ((( &( "right_value" ) )) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "left_value" ) )) # Int |-> (left_value))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) <= INT_MAX) ”

noncomputable def mergingStones_safety_wit_40_split_goal_2 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH5 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH6 : (StonePrefixDone stones_l prefix_l n)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((left + len) <= n)) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** ((( &( "right_value" ) )) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "left_value" ) )) # Int |-> (left_value))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((INT_MIN) <= (left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int))))) ”

noncomputable def mergingStones_safety_wit_41 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum) < best)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH21 : (split < right)) (PreH22 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum)))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((split + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (split + 1)) ”

noncomputable def mergingStones_safety_wit_42 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum) < best)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH21 : (split < right)) (PreH22 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum)))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mergingStones_safety_wit_43 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum) >= best)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH21 : (split < right)) (PreH22 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((split + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (split + 1)) ”

noncomputable def mergingStones_safety_wit_44 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum) >= best)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH21 : (split < right)) (PreH22 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mergingStones_safety_wit_45 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) ,
forall (PreH1 : (split >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) ,
  ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((left * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left * n)) ”

noncomputable def mergingStones_safety_wit_46 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) ,
forall (PreH1 : (split >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) ,
  ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "interval_sum" ) )) # Int |-> (interval_sum))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_47 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (split >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) ,
  (((( &( "dp" ) ) + (((left * n) + right) * sizeof(INT)))) # Int |-> (best))
  ** (intArray.missing_i (( &( "dp" ) ) + ((left * n) * sizeof(INT))) right (0 : Int) n (Znth left dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) left (0 : Int) n n dp_l)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((left + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + 1)) ”

noncomputable def mergingStones_safety_wit_48 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (split >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) ,
  (((( &( "dp" ) ) + (((left * n) + right) * sizeof(INT)))) # Int |-> (best))
  ** (intArray.missing_i (( &( "dp" ) ) + ((left * n) * sizeof(INT))) right (0 : Int) n (Znth left dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) left (0 : Int) n n dp_l)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mergingStones_safety_wit_49 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((len + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (len + 1)) ”

noncomputable def mergingStones_safety_wit_50 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mergingStones_safety_wit_51 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) ,
forall (PreH1 : (len > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (StoneLenDone stones_l dp_l n len)) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def mergingStones_safety_wit_52 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) ,
forall (PreH1 : (len > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (StoneLenDone stones_l dp_l n len)) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (((0 : Int) * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) * n)) ”

noncomputable def mergingStones_safety_wit_53 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) ,
forall (PreH1 : (len > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (StoneLenDone stones_l dp_l n len)) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_54 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) ,
forall (PreH1 : (len > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (StoneLenDone stones_l dp_l n len)) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def mergingStones_safety_wit_55 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) ,
forall (PreH1 : (len > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (StoneLenDone stones_l dp_l n len)) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "stones" ) )) # Ptr |-> (stones))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "width" ) )) # Int |-> (n))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def mergingStones_entail_wit_1 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (((@Zlength Int) (stones_l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) ,
  (intArray.undef_full ( &( "dp" ) ) 64)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
  ** (intArray.full stones n stones_l)
|--
  EX dp_flat : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (stones_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (0 : Int) dp_flat)
  ** (intArray.undef_seg ( &( "dp" ) ) (0 : Int) 64)

noncomputable def mergingStones_entail_wit_2 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (dp_flat : (List Int)) (k : Int) ,
forall (PreH1 : (k < (n * n))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= (n * n))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Int) (stones_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (k + 1) (dp_flat ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (k + 1) 64)
  ** (intArray.full stones n stones_l)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
|--
  EX dp_flat_2 : (List Int),
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= (n * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (stones_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (k + 1) dp_flat_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (k + 1) 64)

noncomputable def mergingStones_entail_wit_3 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (dp_flat : (List Int)) (k : Int) ,
forall (PreH1 : (k >= (n * n))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= (n * n))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Int) (stones_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) ,
  (((( &( "prefix" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "prefix" ) ) 1 9)
  ** (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) k dp_flat)
  ** (intArray.undef_seg ( &( "dp" ) ) k 64)
|--
  EX prefix_l : (List Int), EX dp_init : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (StonePrefixProgress stones_l prefix_l (0 : Int)) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "prefix" ) ) (0 : Int) ((0 : Int) + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) ((0 : Int) + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (dp_flat : (List Int)) (k : Int) ,
forall (PreH1 : ((0 : Int) <= INT_MAX)) (PreH2 : ((0 : Int) >= INT_MIN)) (PreH3 : (k >= (n * n))) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= (n * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 8)) (PreH8 : (((@Zlength Int) (stones_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) ,
  (((( &( "prefix" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg ( &( "prefix" ) ) 1 9)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) k dp_flat)
|--
  EX prefix_l : (List Int), EX dp_init : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (StonePrefixProgress stones_l prefix_l (0 : Int)) ”
  &&  (intArray.seg ( &( "prefix" ) ) (0 : Int) ((0 : Int) + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) ((0 : Int) + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
)

noncomputable def mergingStones_entail_wit_4 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  (intArray.seg ( &( "prefix" ) ) (0 : Int) ((i + 1) + 1) (prefix_l ++ (((Znth (i - (0 : Int)) prefix_l (0 : Int)) + (Znth i stones_l (0 : Int))) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "prefix" ) ) ((i + 1) + 1) (n + 1))
  ** (intArray.full stones n stones_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  EX prefix_l_2 : (List Int), EX dp_init_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init_2))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (StonePrefixProgress stones_l prefix_l_2 (i + 1)) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "prefix" ) ) (0 : Int) ((i + 1) + 1) prefix_l_2)
  ** (intArray.undef_seg ( &( "prefix" ) ) ((i + 1) + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init_2)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  TT && emp 
|--
  “ (StonePrefixProgress stones_l (prefix_l ++ (((Znth (i - (0 : Int)) prefix_l (0 : Int)) + (Znth i stones_l (0 : Int))) :: (@List.nil Int))) (i + 1)) ”
  &&  emp
)

noncomputable def mergingStones_entail_wit_4_split_goal_1 : Prop :=
  forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  (StonePrefixProgress stones_l (prefix_l ++ (((Znth (i - (0 : Int)) prefix_l (0 : Int)) + (Znth i stones_l (0 : Int))) :: (@List.nil Int))) (i + 1))

noncomputable def mergingStones_entail_wit_5 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "prefix" ) ) (0 : Int) (i + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (i + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  EX prefix_l_2 : (List Int), EX dp_l : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l))) ” &&
  “ (StonePrefixDone stones_l prefix_l_2 n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (StoneZeroRows dp_l (0 : Int)) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l_2)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  TT && emp 
|--
  “ (StoneZeroRows dp_init (0 : Int)) ” &&
  “ (StonePrefixDone stones_l prefix_l n) ”
  &&  emp
)

noncomputable def mergingStones_entail_wit_5_split_goal_1 : Prop :=
  forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  (StoneZeroRows dp_init (0 : Int))

noncomputable def mergingStones_entail_wit_5_split_goal_2 : Prop :=
  forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  (StonePrefixDone stones_l prefix_l n)

noncomputable def mergingStones_entail_wit_6 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) ,
forall (PreH1 : (row < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row)) ,
  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  EX prefix_l_2 : (List Int), EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l_2 n) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (StoneZeroProgress dp_l_2 row (0 : Int)) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l_2)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l_2)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) ,
forall (PreH1 : (row < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row)) ,
  TT && emp 
|--
  “ (StoneZeroProgress dp_l row (0 : Int)) ”
  &&  emp
)

noncomputable def mergingStones_entail_wit_6_split_goal_1 : Prop :=
  forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) ,
forall (PreH1 : (row < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row)) ,
  (StoneZeroProgress dp_l row (0 : Int))

noncomputable def mergingStones_entail_wit_7 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) (col : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (col < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row < n)) (PreH10 : ((0 : Int) <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col)) ,
  (((( &( "dp" ) ) + (((row * n) + col) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.missing_i (( &( "dp" ) ) + ((row * n) * sizeof(INT))) col (0 : Int) n (Znth row dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) row (0 : Int) n n dp_l)
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  EX prefix_l_2 : (List Int), EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l_2 n) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < n) ” &&
  “ ((0 : Int) <= (col + 1)) ” &&
  “ ((col + 1) <= n) ” &&
  “ (StoneZeroProgress dp_l_2 row (col + 1)) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l_2)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l_2)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) (col : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= INT_MAX)) (PreH2 : ((0 : Int) >= INT_MIN)) (PreH3 : (col < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH8 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH9 : (StonePrefixDone stones_l prefix_l n)) (PreH10 : ((0 : Int) <= row)) (PreH11 : (row < n)) (PreH12 : ((0 : Int) <= col)) (PreH13 : (col <= n)) (PreH14 : (StoneZeroProgress dp_l row col)) ,
  (((( &( "dp" ) ) + (((row * n) + col) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (intArray.missing_i (( &( "dp" ) ) + ((row * n) * sizeof(INT))) col (0 : Int) n (Znth row dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) row (0 : Int) n n dp_l)
|--
  EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l n) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < n) ” &&
  “ ((0 : Int) <= (col + 1)) ” &&
  “ ((col + 1) <= n) ” &&
  “ (StoneZeroProgress dp_l_2 row (col + 1)) ”
  &&  (intArray2.full ( &( "dp" ) ) n n dp_l_2)
)

noncomputable def mergingStones_entail_wit_8 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) (col : Int) ,
forall (PreH1 : (col >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row < n)) (PreH10 : ((0 : Int) <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col)) ,
  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  EX prefix_l_2 : (List Int), EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l_2 n) ” &&
  “ ((0 : Int) <= (row + 1)) ” &&
  “ ((row + 1) <= n) ” &&
  “ (StoneZeroRows dp_l_2 (row + 1)) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l_2)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l_2)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) (col : Int) ,
forall (PreH1 : (col >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row < n)) (PreH10 : ((0 : Int) <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col)) ,
  TT && emp 
|--
  “ (StoneZeroRows dp_l (row + 1)) ”
  &&  emp
)

noncomputable def mergingStones_entail_wit_8_split_goal_1 : Prop :=
  forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) (col : Int) ,
forall (PreH1 : (col >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row < n)) (PreH10 : ((0 : Int) <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col)) ,
  (StoneZeroRows dp_l (row + 1))

noncomputable def mergingStones_entail_wit_9 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) ,
forall (PreH1 : (row >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row)) ,
  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  EX prefix_l_2 : (List Int), EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l_2 n) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (n + 1)) ” &&
  “ (StoneLenDone stones_l dp_l_2 n 2) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l_2)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l_2)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) ,
forall (PreH1 : (row >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row)) ,
  TT && emp 
|--
  “ (StoneLenDone stones_l dp_l n 2) ”
  &&  emp
)

noncomputable def mergingStones_entail_wit_9_split_goal_1 : Prop :=
  forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) ,
forall (PreH1 : (row >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row <= n)) (PreH10 : (StoneZeroRows dp_l row)) ,
  (StoneLenDone stones_l dp_l n 2)

noncomputable def mergingStones_entail_wit_10 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) ,
forall (PreH1 : (len <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (StoneLenDone stones_l dp_l n len)) ,
  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  EX prefix_l_2 : (List Int), EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l_2 n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((n - len) + 1)) ” &&
  “ (StoneLeftProgress stones_l dp_l_2 n len (0 : Int)) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l_2)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l_2)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) ,
forall (PreH1 : (len <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (StoneLenDone stones_l dp_l n len)) ,
  TT && emp 
|--
  “ (StoneLeftProgress stones_l dp_l n len (0 : Int)) ”
  &&  emp
)

noncomputable def mergingStones_entail_wit_10_split_goal_1 : Prop :=
  forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) ,
forall (PreH1 : (len <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (StoneLenDone stones_l dp_l n len)) ,
  (StoneLeftProgress stones_l dp_l n len (0 : Int))

noncomputable def mergingStones_entail_wit_11 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.full stones n stones_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  EX prefix_l_2 : (List Int), EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l_2 n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + len) <= n) ” &&
  “ (((left + len) - 1) = ((left + len) - 1)) ” &&
  “ (left <= left) ” &&
  “ (left <= ((left + len) - 1)) ” &&
  “ (((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int))) = (sum (((@sublist Int) (left) ((((left + len) - 1) + 1)) (stones_l))))) ” &&
  “ (2 <= ((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int)))) ” &&
  “ (((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int))) <= 8000) ” &&
  “ ((0 : Int) <= 1000000) ” &&
  “ (1000000 <= 1000000) ” &&
  “ (StoneSplitProgress stones_l dp_l_2 n len left left 1000000) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l_2)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l_2)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  TT && emp 
|--
  “ (StoneSplitProgress stones_l dp_l n len left left 1000000) ” &&
  “ (((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int))) <= 8000) ” &&
  “ (2 <= ((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int)))) ” &&
  “ (((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int))) = (sum (((@sublist Int) (left) ((((left + len) - 1) + 1)) (stones_l))))) ”
  &&  emp
)

noncomputable def mergingStones_entail_wit_11_split_goal_1 : Prop :=
  forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  (StoneSplitProgress stones_l dp_l n len left left 1000000)

noncomputable def mergingStones_entail_wit_11_split_goal_2 : Prop :=
  forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  (((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int))) <= 8000)

noncomputable def mergingStones_entail_wit_11_split_goal_3 : Prop :=
  forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  (2 <= ((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int))))

noncomputable def mergingStones_entail_wit_11_split_goal_4 : Prop :=
  forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  (((Znth (((left + len) - 1) + 1) prefix_l (0 : Int)) - (Znth left prefix_l (0 : Int))) = (sum (((@sublist Int) (left) ((((left + len) - 1) + 1)) (stones_l)))))

noncomputable def mergingStones_entail_wit_12 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (split < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) ,
  (((( &( "dp" ) ) + (((left * n) + split) * sizeof(INT)))) # Int |-> (((@Znth Int) (split) ((Znth left dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + ((left * n) * sizeof(INT))) split (0 : Int) n (Znth left dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) left (0 : Int) n n dp_l)
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  EX prefix_l_2 : (List Int), EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l_2 n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + len) <= n) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= split) ” &&
  “ (split <= right) ” &&
  “ (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l))))) ” &&
  “ (2 <= interval_sum) ” &&
  “ (interval_sum <= 8000) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000) ” &&
  “ (StoneSplitProgress stones_l dp_l_2 n len left split best) ” &&
  “ (split < right) ” &&
  “ (((@Znth Int) (split) ((Znth left dp_l __default)) ((0 : Int))) = (Znth split (Znth left dp_l_2 __default) (0 : Int))) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l_2)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l_2)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (split) ((Znth left dp_l __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (split) ((Znth left dp_l __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (split < right)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH8 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH9 : (StonePrefixDone stones_l prefix_l n)) (PreH10 : (2 <= len)) (PreH11 : (len <= n)) (PreH12 : ((0 : Int) <= left)) (PreH13 : ((left + len) <= n)) (PreH14 : (right = ((left + len) - 1))) (PreH15 : (left <= split)) (PreH16 : (split <= right)) (PreH17 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH18 : (2 <= interval_sum)) (PreH19 : (interval_sum <= 8000)) (PreH20 : ((0 : Int) <= best)) (PreH21 : (best <= 1000000)) (PreH22 : (StoneSplitProgress stones_l dp_l n len left split best)) ,
  (((( &( "dp" ) ) + (((left * n) + split) * sizeof(INT)))) # Int |-> (((@Znth Int) (split) ((Znth left dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + ((left * n) * sizeof(INT))) split (0 : Int) n (Znth left dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) left (0 : Int) n n dp_l)
|--
  EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + len) <= n) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= split) ” &&
  “ (split <= right) ” &&
  “ (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l))))) ” &&
  “ (2 <= interval_sum) ” &&
  “ (interval_sum <= 8000) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000) ” &&
  “ (StoneSplitProgress stones_l dp_l_2 n len left split best) ” &&
  “ (split < right) ” &&
  “ (((@Znth Int) (split) ((Znth left dp_l __default)) ((0 : Int))) = (Znth split (Znth left dp_l_2 __default) (0 : Int))) ”
  &&  (intArray2.full ( &( "dp" ) ) n n dp_l_2)
)

noncomputable def mergingStones_entail_wit_13_1 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum) < best)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH21 : (split < right)) (PreH22 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  EX prefix_l_2 : (List Int), EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l_2 n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + len) <= n) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= (split + 1)) ” &&
  “ ((split + 1) <= right) ” &&
  “ (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l))))) ” &&
  “ (2 <= interval_sum) ” &&
  “ (interval_sum <= 8000) ” &&
  “ ((0 : Int) <= ((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum)) ” &&
  “ (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum) <= 1000000) ” &&
  “ (StoneSplitProgress stones_l dp_l_2 n len left (split + 1) ((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum)) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l_2)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l_2)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum) < best)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH8 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH9 : (StonePrefixDone stones_l prefix_l n)) (PreH10 : (2 <= len)) (PreH11 : (len <= n)) (PreH12 : ((0 : Int) <= left)) (PreH13 : ((left + len) <= n)) (PreH14 : (right = ((left + len) - 1))) (PreH15 : (left <= split)) (PreH16 : (split <= right)) (PreH17 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH18 : (2 <= interval_sum)) (PreH19 : (interval_sum <= 8000)) (PreH20 : ((0 : Int) <= best)) (PreH21 : (best <= 1000000)) (PreH22 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH23 : (split < right)) (PreH24 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
|--
  EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + len) <= n) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= (split + 1)) ” &&
  “ ((split + 1) <= right) ” &&
  “ (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l))))) ” &&
  “ (2 <= interval_sum) ” &&
  “ (interval_sum <= 8000) ” &&
  “ ((0 : Int) <= ((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum)) ” &&
  “ (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum) <= 1000000) ” &&
  “ (StoneSplitProgress stones_l dp_l_2 n len left (split + 1) ((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum)) ”
  &&  (intArray2.full ( &( "dp" ) ) n n dp_l_2)
)

noncomputable def mergingStones_entail_wit_13_2 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum) >= best)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH21 : (split < right)) (PreH22 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  EX prefix_l_2 : (List Int), EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l_2 n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + len) <= n) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= (split + 1)) ” &&
  “ ((split + 1) <= right) ” &&
  “ (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l))))) ” &&
  “ (2 <= interval_sum) ” &&
  “ (interval_sum <= 8000) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000) ” &&
  “ (StoneSplitProgress stones_l dp_l_2 n len left (split + 1) best) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l_2)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l_2)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (((left_value + ((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))) + interval_sum) >= best)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH8 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH9 : (StonePrefixDone stones_l prefix_l n)) (PreH10 : (2 <= len)) (PreH11 : (len <= n)) (PreH12 : ((0 : Int) <= left)) (PreH13 : ((left + len) <= n)) (PreH14 : (right = ((left + len) - 1))) (PreH15 : (left <= split)) (PreH16 : (split <= right)) (PreH17 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH18 : (2 <= interval_sum)) (PreH19 : (interval_sum <= 8000)) (PreH20 : ((0 : Int) <= best)) (PreH21 : (best <= 1000000)) (PreH22 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH23 : (split < right)) (PreH24 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
|--
  EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + len) <= n) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= (split + 1)) ” &&
  “ ((split + 1) <= right) ” &&
  “ (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l))))) ” &&
  “ (2 <= interval_sum) ” &&
  “ (interval_sum <= 8000) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000) ” &&
  “ (StoneSplitProgress stones_l dp_l_2 n len left (split + 1) best) ”
  &&  (intArray2.full ( &( "dp" ) ) n n dp_l_2)
)

noncomputable def mergingStones_entail_wit_14 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (split >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) ,
  (((( &( "dp" ) ) + (((left * n) + right) * sizeof(INT)))) # Int |-> (best))
  ** (intArray.missing_i (( &( "dp" ) ) + ((left * n) * sizeof(INT))) right (0 : Int) n (Znth left dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) left (0 : Int) n n dp_l)
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  EX prefix_l_2 : (List Int), EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l_2 n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= (left + 1)) ” &&
  “ ((left + 1) <= ((n - len) + 1)) ” &&
  “ (StoneLeftProgress stones_l dp_l_2 n len (left + 1)) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l_2)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l_2)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (best <= INT_MAX)) (PreH2 : (best >= INT_MIN)) (PreH3 : (split >= right)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH8 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH9 : (StonePrefixDone stones_l prefix_l n)) (PreH10 : (2 <= len)) (PreH11 : (len <= n)) (PreH12 : ((0 : Int) <= left)) (PreH13 : ((left + len) <= n)) (PreH14 : (right = ((left + len) - 1))) (PreH15 : (left <= split)) (PreH16 : (split <= right)) (PreH17 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH18 : (2 <= interval_sum)) (PreH19 : (interval_sum <= 8000)) (PreH20 : ((0 : Int) <= best)) (PreH21 : (best <= 1000000)) (PreH22 : (StoneSplitProgress stones_l dp_l n len left split best)) ,
  (((( &( "dp" ) ) + (((left * n) + right) * sizeof(INT)))) # Int |-> (best))
  ** (intArray.missing_i (( &( "dp" ) ) + ((left * n) * sizeof(INT))) right (0 : Int) n (Znth left dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) left (0 : Int) n n dp_l)
|--
  EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= (left + 1)) ” &&
  “ ((left + 1) <= ((n - len) + 1)) ” &&
  “ (StoneLeftProgress stones_l dp_l_2 n len (left + 1)) ”
  &&  (intArray2.full ( &( "dp" ) ) n n dp_l_2)
)

noncomputable def mergingStones_entail_wit_15 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  EX prefix_l_2 : (List Int), EX dp_l_2 : (List (List Int)),
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l_2))) ” &&
  “ (StonePrefixDone stones_l prefix_l_2 n) ” &&
  “ (2 <= (len + 1)) ” &&
  “ ((len + 1) <= (n + 1)) ” &&
  “ (StoneLenDone stones_l dp_l_2 n (len + 1)) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l_2)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l_2)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  TT && emp 
|--
  “ (StoneLenDone stones_l dp_l n (len + 1)) ”
  &&  emp
)

noncomputable def mergingStones_entail_wit_15_split_goal_1 : Prop :=
  forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  (StoneLenDone stones_l dp_l n (len + 1))

noncomputable def mergingStones_entail_wit_16 : Prop :=
  (
forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (len > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (StoneLenDone stones_l dp_l n len)) ,
  (((( &( "dp" ) ) + ((((0 : Int) * n) + (n - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((n - 1)) ((Znth (0 : Int) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((0 : Int) * n) * sizeof(INT))) (n - 1) (0 : Int) n (Znth (0 : Int) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (0 : Int) (0 : Int) n n dp_l)
  ** ((( &( "width" ) )) # Int |-> (n))
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (StoneMinimumCost stones_l ((@Znth Int) ((n - 1)) ((Znth (0 : Int) dp_l __default)) ((0 : Int)))) ”
  &&  (intArray.full stones n stones_l)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
  ** (intArray.undef_full ( &( "dp" ) ) 64)
  ** ((( &( "width" ) )) # Int |->_)
) ∨
(
forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) ((n - 1)) ((Znth (0 : Int) dp_l __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) ((n - 1)) ((Znth (0 : Int) dp_l __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (len > n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH8 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH9 : (StonePrefixDone stones_l prefix_l n)) (PreH10 : (2 <= len)) (PreH11 : (len <= (n + 1))) (PreH12 : (StoneLenDone stones_l dp_l n len)) ,
  (((( &( "dp" ) ) + ((((0 : Int) * n) + (n - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((n - 1)) ((Znth (0 : Int) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((0 : Int) * n) * sizeof(INT))) (n - 1) (0 : Int) n (Znth (0 : Int) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (0 : Int) (0 : Int) n n dp_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (StoneMinimumCost stones_l ((@Znth Int) ((n - 1)) ((Znth (0 : Int) dp_l __default)) ((0 : Int)))) ”
  &&  (intArray.undef_full ( &( "prefix" ) ) 9)
  ** (intArray.undef_full ( &( "dp" ) ) 64)
)

noncomputable def mergingStones_entail_wit_16_split_goal_1 : Prop :=
  forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) ((n - 1)) ((Znth (0 : Int) dp_l __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) ((n - 1)) ((Znth (0 : Int) dp_l __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (len > n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH8 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH9 : (StonePrefixDone stones_l prefix_l n)) (PreH10 : (2 <= len)) (PreH11 : (len <= (n + 1))) (PreH12 : (StoneLenDone stones_l dp_l n len)) ,
  (((( &( "dp" ) ) + ((((0 : Int) * n) + (n - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((n - 1)) ((Znth (0 : Int) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((0 : Int) * n) * sizeof(INT))) (n - 1) (0 : Int) n (Znth (0 : Int) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (0 : Int) (0 : Int) n n dp_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (StoneMinimumCost stones_l ((@Znth Int) ((n - 1)) ((Znth (0 : Int) dp_l __default)) ((0 : Int)))) ”

noncomputable def mergingStones_entail_wit_16_split_goal_spatial : Prop :=
  forall (stones_l : (List Int)) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) ((n - 1)) ((Znth (0 : Int) dp_l __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) ((n - 1)) ((Znth (0 : Int) dp_l __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (len > n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH8 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH9 : (StonePrefixDone stones_l prefix_l n)) (PreH10 : (2 <= len)) (PreH11 : (len <= (n + 1))) (PreH12 : (StoneLenDone stones_l dp_l n len)) ,
  (((( &( "dp" ) ) + ((((0 : Int) * n) + (n - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((n - 1)) ((Znth (0 : Int) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((0 : Int) * n) * sizeof(INT))) (n - 1) (0 : Int) n (Znth (0 : Int) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (0 : Int) (0 : Int) n n dp_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  (intArray.undef_full ( &( "prefix" ) ) 9)
  ** (intArray.undef_full ( &( "dp" ) ) 64)

noncomputable def mergingStones_return_wit_1 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (result : Int) ,
forall (PreH1 : (StoneMinimumCost stones_l result)) ,
  (intArray.full stones n stones_l)
|--
  “ (StoneMinimumCost stones_l result) ”
  &&  (intArray.full stones n stones_l)

noncomputable def mergingStones_partial_solve_wit_1 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (dp_flat : (List Int)) (k : Int) ,
forall (PreH1 : (k < (n * n))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= (n * n))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Int) (stones_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) ,
  (intArray.full stones n stones_l)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) k dp_flat)
  ** (intArray.undef_seg ( &( "dp" ) ) k 64)
|--
  “ (k < (n * n)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= (n * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (stones_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ”
  &&  (((( &( "dp" ) ) + (k * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp" ) ) (k + 1) 64)
  ** (intArray.full stones n stones_l)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) k dp_flat)

noncomputable def mergingStones_partial_solve_wit_2 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (dp_flat : (List Int)) (k : Int) ,
forall (PreH1 : (k >= (n * n))) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= (n * n))) (PreH4 : (1 <= n)) (PreH5 : (n <= 8)) (PreH6 : (((@Zlength Int) (stones_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) ,
  (intArray.full stones n stones_l)
  ** (intArray.undef_full ( &( "prefix" ) ) 9)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) k dp_flat)
  ** (intArray.undef_seg ( &( "dp" ) ) k 64)
|--
  “ (k >= (n * n)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= (n * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ (((@Zlength Int) (stones_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ”
  &&  (((( &( "prefix" ) ) + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "prefix" ) ) 1 9)
  ** (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) k dp_flat)
  ** (intArray.undef_seg ( &( "dp" ) ) k 64)

noncomputable def mergingStones_partial_solve_wit_3 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "prefix" ) ) (0 : Int) (i + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (i + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (StonePrefixProgress stones_l prefix_l i) ”
  &&  (((( &( "prefix" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) prefix_l (0 : Int))))
  ** (intArray.missing_i ( &( "prefix" ) ) i (0 : Int) (i + 1) prefix_l)
  ** (intArray.full stones n stones_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (i + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)

noncomputable def mergingStones_partial_solve_wit_4 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  (intArray.seg ( &( "prefix" ) ) (0 : Int) (i + 1) prefix_l)
  ** (intArray.full stones n stones_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (i + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (StonePrefixProgress stones_l prefix_l i) ”
  &&  (((stones + (i * sizeof(INT)))) # Int |-> ((Znth i stones_l (0 : Int))))
  ** (intArray.missing_i stones i (0 : Int) n stones_l)
  ** (intArray.seg ( &( "prefix" ) ) (0 : Int) (i + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (i + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)

noncomputable def mergingStones_partial_solve_wit_5 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_init : (List (List Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (StonePrefixProgress stones_l prefix_l i)) ,
  (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "prefix" ) ) (0 : Int) (i + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (i + 1) (n + 1))
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_init))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (StonePrefixProgress stones_l prefix_l i) ”
  &&  (((( &( "prefix" ) ) + ((i + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "prefix" ) ) ((i + 1) + 1) (n + 1))
  ** (intArray.full stones n stones_l)
  ** (intArray.seg ( &( "prefix" ) ) (0 : Int) (i + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_init)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)

noncomputable def mergingStones_partial_solve_wit_6 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (row : Int) (col : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (col < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : ((0 : Int) <= row)) (PreH9 : (row < n)) (PreH10 : ((0 : Int) <= col)) (PreH11 : (col <= n)) (PreH12 : (StoneZeroProgress dp_l row col)) ,
  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (col < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l))) ” &&
  “ (StonePrefixDone stones_l prefix_l n) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < n) ” &&
  “ ((0 : Int) <= col) ” &&
  “ (col <= n) ” &&
  “ (StoneZeroProgress dp_l row col) ”
  &&  (((( &( "dp" ) ) + (((row * n) + col) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i (( &( "dp" ) ) + ((row * n) * sizeof(INT))) col (0 : Int) n (Znth row dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) row (0 : Int) n n dp_l)
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)

noncomputable def mergingStones_partial_solve_wit_7 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((left + len) <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l))) ” &&
  “ (StonePrefixDone stones_l prefix_l n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= ((n - len) + 1)) ” &&
  “ (StoneLeftProgress stones_l dp_l n len left) ”
  &&  (((( &( "prefix" ) ) + ((((left + len) - 1) + 1) * sizeof(INT)))) # Int |-> ((Znth (((left + len) - 1) + 1) prefix_l (0 : Int))))
  ** (intArray.missing_i ( &( "prefix" ) ) (((left + len) - 1) + 1) (0 : Int) (n + 1) prefix_l)
  ** (intArray.full stones n stones_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)

noncomputable def mergingStones_partial_solve_wit_8 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) ,
forall (PreH1 : ((left + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= ((n - len) + 1))) (PreH12 : (StoneLeftProgress stones_l dp_l n len left)) ,
  (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.full stones n stones_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ ((left + len) <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l))) ” &&
  “ (StonePrefixDone stones_l prefix_l n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= ((n - len) + 1)) ” &&
  “ (StoneLeftProgress stones_l dp_l n len left) ”
  &&  (((( &( "prefix" ) ) + (left * sizeof(INT)))) # Int |-> ((Znth left prefix_l (0 : Int))))
  ** (intArray.missing_i ( &( "prefix" ) ) left (0 : Int) (n + 1) prefix_l)
  ** (intArray.full stones n stones_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)

noncomputable def mergingStones_partial_solve_wit_9 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (split < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) ,
  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (split < right) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l))) ” &&
  “ (StonePrefixDone stones_l prefix_l n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + len) <= n) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= split) ” &&
  “ (split <= right) ” &&
  “ (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l))))) ” &&
  “ (2 <= interval_sum) ” &&
  “ (interval_sum <= 8000) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000) ” &&
  “ (StoneSplitProgress stones_l dp_l n len left split best) ”
  &&  (((( &( "dp" ) ) + (((left * n) + split) * sizeof(INT)))) # Int |-> (((@Znth Int) (split) ((Znth left dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + ((left * n) * sizeof(INT))) split (0 : Int) n (Znth left dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) left (0 : Int) n n dp_l)
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)

noncomputable def mergingStones_partial_solve_wit_10 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) (left_value : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH5 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH6 : (StonePrefixDone stones_l prefix_l n)) (PreH7 : (2 <= len)) (PreH8 : (len <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((left + len) <= n)) (PreH11 : (right = ((left + len) - 1))) (PreH12 : (left <= split)) (PreH13 : (split <= right)) (PreH14 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH15 : (2 <= interval_sum)) (PreH16 : (interval_sum <= 8000)) (PreH17 : ((0 : Int) <= best)) (PreH18 : (best <= 1000000)) (PreH19 : (StoneSplitProgress stones_l dp_l n len left split best)) (PreH20 : (split < right)) (PreH21 : (left_value = (Znth split (Znth left dp_l __default) (0 : Int)))) ,
  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l))) ” &&
  “ (StonePrefixDone stones_l prefix_l n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + len) <= n) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= split) ” &&
  “ (split <= right) ” &&
  “ (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l))))) ” &&
  “ (2 <= interval_sum) ” &&
  “ (interval_sum <= 8000) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000) ” &&
  “ (StoneSplitProgress stones_l dp_l n len left split best) ” &&
  “ (split < right) ” &&
  “ (left_value = (Znth split (Znth left dp_l __default) (0 : Int))) ”
  &&  (((( &( "dp" ) ) + ((((split + 1) * n) + right) * sizeof(INT)))) # Int |-> (((@Znth Int) (right) ((Znth (split + 1) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((split + 1) * n) * sizeof(INT))) right (0 : Int) n (Znth (split + 1) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (split + 1) (0 : Int) n n dp_l)
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)

noncomputable def mergingStones_partial_solve_wit_11 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) (left : Int) (right : Int) (split : Int) (interval_sum : Int) (best : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (split >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((left + len) <= n)) (PreH12 : (right = ((left + len) - 1))) (PreH13 : (left <= split)) (PreH14 : (split <= right)) (PreH15 : (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l)))))) (PreH16 : (2 <= interval_sum)) (PreH17 : (interval_sum <= 8000)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000)) (PreH20 : (StoneSplitProgress stones_l dp_l n len left split best)) ,
  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (split >= right) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l))) ” &&
  “ (StonePrefixDone stones_l prefix_l n) ” &&
  “ (2 <= len) ” &&
  “ (len <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + len) <= n) ” &&
  “ (right = ((left + len) - 1)) ” &&
  “ (left <= split) ” &&
  “ (split <= right) ” &&
  “ (interval_sum = (sum (((@sublist Int) (left) ((right + 1)) (stones_l))))) ” &&
  “ (2 <= interval_sum) ” &&
  “ (interval_sum <= 8000) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000) ” &&
  “ (StoneSplitProgress stones_l dp_l n len left split best) ”
  &&  (((( &( "dp" ) ) + (((left * n) + right) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i (( &( "dp" ) ) + ((left * n) * sizeof(INT))) right (0 : Int) n (Znth left dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) left (0 : Int) n n dp_l)
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)

noncomputable def mergingStones_partial_solve_wit_12 : Prop :=
  forall (stones_l : (List Int)) (stones : Int) (n : Int) (prefix_l : (List Int)) (dp_l : (List (List Int))) (len : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (len > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l)) (PreH6 : ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l)))) (PreH7 : (StonePrefixDone stones_l prefix_l n)) (PreH8 : (2 <= len)) (PreH9 : (len <= (n + 1))) (PreH10 : (StoneLenDone stones_l dp_l n len)) ,
  (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray2.full ( &( "dp" ) ) n n dp_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)
|--
  “ (len > n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 8) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) stones_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) stones_l) ” &&
  “ ((@Forall Int) ((@Eq Int) (n)) ((@List.map (List Int) Int) ((@Zlength Int)) (dp_l))) ” &&
  “ (StonePrefixDone stones_l prefix_l n) ” &&
  “ (2 <= len) ” &&
  “ (len <= (n + 1)) ” &&
  “ (StoneLenDone stones_l dp_l n len) ”
  &&  (((( &( "dp" ) ) + ((((0 : Int) * n) + (n - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((n - 1)) ((Znth (0 : Int) dp_l __default)) ((0 : Int)))))
  ** (intArray.missing_i (( &( "dp" ) ) + (((0 : Int) * n) * sizeof(INT))) (n - 1) (0 : Int) n (Znth (0 : Int) dp_l __default))
  ** (intArray2.missing_i ( &( "dp" ) ) (0 : Int) (0 : Int) n n dp_l)
  ** (intArray.full stones n stones_l)
  ** (intArray.full ( &( "prefix" ) ) (n + 1) prefix_l)
  ** (intArray.undef_seg ( &( "prefix" ) ) (n + 1) 9)
  ** (intArray.undef_seg ( &( "dp" ) ) (n * n) 64)


structure VC_Correct : Type where
  proof_of_mergingStones_safety_wit_1 : mergingStones_safety_wit_1
  proof_of_mergingStones_safety_wit_2 : mergingStones_safety_wit_2
  proof_of_mergingStones_safety_wit_3 : mergingStones_safety_wit_3
  proof_of_mergingStones_safety_wit_4 : mergingStones_safety_wit_4
  proof_of_mergingStones_safety_wit_5 : mergingStones_safety_wit_5
  proof_of_mergingStones_safety_wit_6 : mergingStones_safety_wit_6
  proof_of_mergingStones_safety_wit_7 : mergingStones_safety_wit_7
  proof_of_mergingStones_safety_wit_8 : mergingStones_safety_wit_8
  proof_of_mergingStones_safety_wit_9 : mergingStones_safety_wit_9
  proof_of_mergingStones_safety_wit_10 : mergingStones_safety_wit_10
  proof_of_mergingStones_safety_wit_12 : mergingStones_safety_wit_12
  proof_of_mergingStones_safety_wit_13 : mergingStones_safety_wit_13
  proof_of_mergingStones_safety_wit_14 : mergingStones_safety_wit_14
  proof_of_mergingStones_safety_wit_15 : mergingStones_safety_wit_15
  proof_of_mergingStones_safety_wit_16 : mergingStones_safety_wit_16
  proof_of_mergingStones_safety_wit_17 : mergingStones_safety_wit_17
  proof_of_mergingStones_safety_wit_18 : mergingStones_safety_wit_18
  proof_of_mergingStones_safety_wit_19 : mergingStones_safety_wit_19
  proof_of_mergingStones_safety_wit_20 : mergingStones_safety_wit_20
  proof_of_mergingStones_safety_wit_21 : mergingStones_safety_wit_21
  proof_of_mergingStones_safety_wit_22 : mergingStones_safety_wit_22
  proof_of_mergingStones_safety_wit_23 : mergingStones_safety_wit_23
  proof_of_mergingStones_safety_wit_24 : mergingStones_safety_wit_24
  proof_of_mergingStones_safety_wit_25 : mergingStones_safety_wit_25
  proof_of_mergingStones_safety_wit_26 : mergingStones_safety_wit_26
  proof_of_mergingStones_safety_wit_27 : mergingStones_safety_wit_27
  proof_of_mergingStones_safety_wit_28 : mergingStones_safety_wit_28
  proof_of_mergingStones_safety_wit_30 : mergingStones_safety_wit_30
  proof_of_mergingStones_safety_wit_31 : mergingStones_safety_wit_31
  proof_of_mergingStones_safety_wit_32 : mergingStones_safety_wit_32
  proof_of_mergingStones_safety_wit_33 : mergingStones_safety_wit_33
  proof_of_mergingStones_safety_wit_34 : mergingStones_safety_wit_34
  proof_of_mergingStones_safety_wit_35 : mergingStones_safety_wit_35
  proof_of_mergingStones_safety_wit_36 : mergingStones_safety_wit_36
  proof_of_mergingStones_safety_wit_37 : mergingStones_safety_wit_37
  proof_of_mergingStones_safety_wit_38 : mergingStones_safety_wit_38
  proof_of_mergingStones_safety_wit_41 : mergingStones_safety_wit_41
  proof_of_mergingStones_safety_wit_42 : mergingStones_safety_wit_42
  proof_of_mergingStones_safety_wit_43 : mergingStones_safety_wit_43
  proof_of_mergingStones_safety_wit_44 : mergingStones_safety_wit_44
  proof_of_mergingStones_safety_wit_45 : mergingStones_safety_wit_45
  proof_of_mergingStones_safety_wit_46 : mergingStones_safety_wit_46
  proof_of_mergingStones_safety_wit_47 : mergingStones_safety_wit_47
  proof_of_mergingStones_safety_wit_48 : mergingStones_safety_wit_48
  proof_of_mergingStones_safety_wit_49 : mergingStones_safety_wit_49
  proof_of_mergingStones_safety_wit_50 : mergingStones_safety_wit_50
  proof_of_mergingStones_safety_wit_51 : mergingStones_safety_wit_51
  proof_of_mergingStones_safety_wit_52 : mergingStones_safety_wit_52
  proof_of_mergingStones_safety_wit_53 : mergingStones_safety_wit_53
  proof_of_mergingStones_safety_wit_54 : mergingStones_safety_wit_54
  proof_of_mergingStones_safety_wit_55 : mergingStones_safety_wit_55
  proof_of_mergingStones_entail_wit_1 : mergingStones_entail_wit_1
  proof_of_mergingStones_entail_wit_2 : mergingStones_entail_wit_2
  proof_of_mergingStones_return_wit_1 : mergingStones_return_wit_1
  proof_of_mergingStones_partial_solve_wit_1 : mergingStones_partial_solve_wit_1
  proof_of_mergingStones_partial_solve_wit_2 : mergingStones_partial_solve_wit_2
  proof_of_mergingStones_partial_solve_wit_3 : mergingStones_partial_solve_wit_3
  proof_of_mergingStones_partial_solve_wit_4 : mergingStones_partial_solve_wit_4
  proof_of_mergingStones_partial_solve_wit_5 : mergingStones_partial_solve_wit_5
  proof_of_mergingStones_partial_solve_wit_6 : mergingStones_partial_solve_wit_6
  proof_of_mergingStones_partial_solve_wit_7 : mergingStones_partial_solve_wit_7
  proof_of_mergingStones_partial_solve_wit_8 : mergingStones_partial_solve_wit_8
  proof_of_mergingStones_partial_solve_wit_9 : mergingStones_partial_solve_wit_9
  proof_of_mergingStones_partial_solve_wit_10 : mergingStones_partial_solve_wit_10
  proof_of_mergingStones_partial_solve_wit_11 : mergingStones_partial_solve_wit_11
  proof_of_mergingStones_partial_solve_wit_12 : mergingStones_partial_solve_wit_12
  proof_of_mergingStones_safety_wit_11 : mergingStones_safety_wit_11
  proof_of_mergingStones_safety_wit_29 : mergingStones_safety_wit_29
  proof_of_mergingStones_safety_wit_39 : mergingStones_safety_wit_39
  proof_of_mergingStones_safety_wit_40 : mergingStones_safety_wit_40
  proof_of_mergingStones_entail_wit_3 : mergingStones_entail_wit_3
  proof_of_mergingStones_entail_wit_4 : mergingStones_entail_wit_4
  proof_of_mergingStones_entail_wit_5 : mergingStones_entail_wit_5
  proof_of_mergingStones_entail_wit_6 : mergingStones_entail_wit_6
  proof_of_mergingStones_entail_wit_7 : mergingStones_entail_wit_7
  proof_of_mergingStones_entail_wit_8 : mergingStones_entail_wit_8
  proof_of_mergingStones_entail_wit_9 : mergingStones_entail_wit_9
  proof_of_mergingStones_entail_wit_10 : mergingStones_entail_wit_10
  proof_of_mergingStones_entail_wit_11 : mergingStones_entail_wit_11
  proof_of_mergingStones_entail_wit_12 : mergingStones_entail_wit_12
  proof_of_mergingStones_entail_wit_13_1 : mergingStones_entail_wit_13_1
  proof_of_mergingStones_entail_wit_13_2 : mergingStones_entail_wit_13_2
  proof_of_mergingStones_entail_wit_14 : mergingStones_entail_wit_14
  proof_of_mergingStones_entail_wit_15 : mergingStones_entail_wit_15
  proof_of_mergingStones_entail_wit_16 : mergingStones_entail_wit_16

end SimpleC.EE.LLM_bench.Algorithms.merging_stones.merging_stones_goal
