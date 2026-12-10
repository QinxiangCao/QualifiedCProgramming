import SimpleC.SL.LeanPrinterPrelude


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.IntArray2D_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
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

noncomputable def max_fill_array2_safety_wit_1 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= grid_rows)) (PreH2 : (grid_rows <= 100)) (PreH3 : ((0 : Int) <= grid_cols)) (PreH4 : (grid_cols <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 10)) (PreH7 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < grid_rows)) -> (((@Zlength Int) ((Znth i rows __default))) = grid_cols))) (PreH9 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < grid_rows)) ∧ ((0 : Int) <= j)) ∧ (j < grid_cols)) -> (((0 : Int) <= (Znth j (Znth i rows __default) (0 : Int))) ∧ ((Znth j (Znth i rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "out" ) )) # Int |->_)
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_fill_array2_safety_wit_2 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= grid_rows)) (PreH2 : (grid_rows <= 100)) (PreH3 : ((0 : Int) <= grid_cols)) (PreH4 : (grid_cols <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 10)) (PreH7 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < grid_rows)) -> (((@Zlength Int) ((Znth i rows __default))) = grid_cols))) (PreH9 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < grid_rows)) ∧ ((0 : Int) <= j)) ∧ (j < grid_cols)) -> (((0 : Int) <= (Znth j (Znth i rows __default) (0 : Int))) ∧ ((Znth j (Znth i rows __default) (0 : Int)) <= 1)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "out" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_fill_array2_safety_wit_3 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < grid_rows)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : ((0 : Int) <= out)) (PreH14 : (out <= (i * grid_cols))) ,
  ((( &( "sum" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_fill_array2_safety_wit_4 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < grid_rows)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : ((0 : Int) <= out)) (PreH14 : (out <= (i * grid_cols))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "sum" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_fill_array2_safety_wit_5 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < grid_rows)) (PreH16 : ((0 : Int) <= sum)) (PreH17 : (sum <= j)) (PreH18 : ((0 : Int) <= out)) (PreH19 : (out <= (i * grid_cols))) ,
  (((grid + (((i * grid_cols) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0 : Int) grid_cols (Znth i rows __default))
  ** (intArray2.missing_i grid i (0 : Int) grid_rows grid_cols rows)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> ((sum + ((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))))))
  ** ((( &( "out" ) )) # Int |-> (out))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def max_fill_array2_safety_wit_6 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < grid_rows)) (PreH16 : ((0 : Int) <= sum)) (PreH17 : (sum <= j)) (PreH18 : ((0 : Int) <= out)) (PreH19 : (out <= (i * grid_cols))) ,
  (((grid + (((i * grid_cols) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0 : Int) grid_cols (Znth i rows __default))
  ** (intArray2.missing_i grid i (0 : Int) grid_rows grid_cols rows)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> ((sum + ((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))))))
  ** ((( &( "out" ) )) # Int |-> (out))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_fill_array2_safety_wit_7 : Prop :=
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < grid_rows)) (PreH16 : ((0 : Int) <= sum)) (PreH17 : (sum <= j)) (PreH18 : ((0 : Int) <= out)) (PreH19 : (out <= (i * grid_cols))) ,
  (((grid + (((i * grid_cols) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0 : Int) grid_cols (Znth i rows __default))
  ** (intArray2.missing_i grid i (0 : Int) grid_rows grid_cols rows)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
|--
  “ ((sum + ((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + ((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))))) ”
) ∨
(
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < grid_rows)) (PreH16 : ((0 : Int) <= sum)) (PreH17 : (sum <= j)) (PreH18 : ((0 : Int) <= out)) (PreH19 : (out <= (i * grid_cols))) ,
  (((grid + (((i * grid_cols) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0 : Int) grid_cols (Znth i rows __default))
  ** (intArray2.missing_i grid i (0 : Int) grid_rows grid_cols rows)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
|--
  “ ((sum + ((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + ((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))))) ”
)

noncomputable def max_fill_array2_safety_wit_7_split_goal_1 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < grid_rows)) (PreH16 : ((0 : Int) <= sum)) (PreH17 : (sum <= j)) (PreH18 : ((0 : Int) <= out)) (PreH19 : (out <= (i * grid_cols))) ,
  (((grid + (((i * grid_cols) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0 : Int) grid_cols (Znth i rows __default))
  ** (intArray2.missing_i grid i (0 : Int) grid_rows grid_cols rows)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
|--
  “ ((sum + ((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))) <= INT_MAX) ”

noncomputable def max_fill_array2_safety_wit_7_split_goal_2 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < grid_rows)) (PreH16 : ((0 : Int) <= sum)) (PreH17 : (sum <= j)) (PreH18 : ((0 : Int) <= out)) (PreH19 : (out <= (i * grid_cols))) ,
  (((grid + (((i * grid_cols) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0 : Int) grid_cols (Znth i rows __default))
  ** (intArray2.missing_i grid i (0 : Int) grid_rows grid_cols rows)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
|--
  “ ((INT_MIN) <= (sum + ((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))))) ”

noncomputable def max_fill_array2_safety_wit_8 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < grid_rows)) (PreH16 : ((0 : Int) <= sum)) (PreH17 : (sum <= j)) (PreH18 : ((0 : Int) <= out)) (PreH19 : (out <= (i * grid_cols))) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((i * grid_cols) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * grid_cols)) ”

noncomputable def max_fill_array2_safety_wit_9 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < grid_rows)) (PreH16 : ((0 : Int) <= sum)) (PreH17 : (sum <= j)) (PreH18 : ((0 : Int) <= out)) (PreH19 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_fill_array2_safety_wit_10 : Prop :=
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((out + ((Z.quot (sum - 1) capacity) + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (out + ((Z.quot (sum - 1) capacity) + 1))) ”
) ∨
(
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((out + ((Z.quot (sum - 1) capacity) + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (out + ((Z.quot (sum - 1) capacity) + 1))) ”
)

noncomputable def max_fill_array2_safety_wit_10_split_goal_1 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((out + ((Z.quot (sum - 1) capacity) + 1)) <= INT_MAX) ”

noncomputable def max_fill_array2_safety_wit_10_split_goal_2 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((INT_MIN) <= (out + ((Z.quot (sum - 1) capacity) + 1))) ”

noncomputable def max_fill_array2_safety_wit_11 : Prop :=
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ (((Z.quot (sum - 1) capacity) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (sum - 1) capacity) + 1)) ”
) ∨
(
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ (((Z.quot (sum - 1) capacity) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (sum - 1) capacity) + 1)) ”
)

noncomputable def max_fill_array2_safety_wit_11_split_goal_1 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ (((Z.quot (sum - 1) capacity) + 1) <= INT_MAX) ”

noncomputable def max_fill_array2_safety_wit_11_split_goal_2 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((INT_MIN) <= ((Z.quot (sum - 1) capacity) + 1)) ”

noncomputable def max_fill_array2_safety_wit_12 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ (((sum - 1) ≠ (INT_MIN)) ∨ (capacity ≠ (-1))) ” &&
  “ (capacity ≠ (0 : Int)) ”

noncomputable def max_fill_array2_safety_wit_13 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((sum - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum - 1)) ”

noncomputable def max_fill_array2_safety_wit_14 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_fill_array2_safety_wit_15 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_fill_array2_safety_wit_16 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out" ) )) # Int |-> ((out + ((Z.quot (sum - 1) capacity) + 1))))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def max_fill_array2_safety_wit_17 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out" ) )) # Int |-> ((out + ((Z.quot (sum - 1) capacity) + 1))))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_fill_array2_safety_wit_18 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum <= (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def max_fill_array2_safety_wit_19 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum <= (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((( &( "grid_rows" ) )) # Int |-> (grid_rows))
  ** ((( &( "grid_cols" ) )) # Int |-> (grid_cols))
  ** ((( &( "grid" ) )) # Ptr |-> (grid))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "out" ) )) # Int |-> (out))
  ** (intArray2.full grid grid_rows grid_cols rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_fill_array2_entail_wit_1 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= grid_rows)) (PreH2 : (grid_rows <= 100)) (PreH3 : ((0 : Int) <= grid_cols)) (PreH4 : (grid_cols <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 10)) (PreH7 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < grid_rows)) -> (((@Zlength Int) ((Znth i rows __default))) = grid_cols))) (PreH9 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < grid_rows)) ∧ ((0 : Int) <= j)) ∧ (j < grid_cols)) -> (((0 : Int) <= (Znth j (Znth i rows __default) (0 : Int))) ∧ ((Znth j (Znth i rows __default) (0 : Int)) <= 1)))) ,
  (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ (grid_rows <= 100) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ (grid_cols <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 10) ” &&
  “ (((@Zlength (List Int)) (rows)) = grid_rows) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((0 : Int) * grid_cols)) ”
  &&  (intArray2.full grid grid_rows grid_cols rows)

noncomputable def max_fill_array2_entail_wit_2 : Prop :=
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < grid_rows)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : ((0 : Int) <= out)) (PreH14 : (out <= (i * grid_cols))) ,
  (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ (grid_rows <= 100) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ (grid_cols <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 10) ” &&
  “ (((@Zlength (List Int)) (rows)) = grid_rows) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1))) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < grid_rows) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= out) ” &&
  “ (out <= (i * grid_cols)) ”
  &&  (intArray2.full grid grid_rows grid_cols rows)
) ∨
(
forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < grid_rows)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : ((0 : Int) <= out)) (PreH14 : (out <= (i * grid_cols))) ,
  TT && emp 
|--
  “ (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols) ”
  &&  emp
)

noncomputable def max_fill_array2_entail_wit_2_split_goal_1 : Prop :=
  forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < grid_rows)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : ((0 : Int) <= out)) (PreH14 : (out <= (i * grid_cols))) ,
  (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)

noncomputable def max_fill_array2_entail_wit_3 : Prop :=
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < grid_rows)) (PreH16 : ((0 : Int) <= sum)) (PreH17 : (sum <= j)) (PreH18 : ((0 : Int) <= out)) (PreH19 : (out <= (i * grid_cols))) ,
  (((grid + (((i * grid_cols) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0 : Int) grid_cols (Znth i rows __default))
  ** (intArray2.missing_i grid i (0 : Int) grid_rows grid_cols rows)
|--
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= grid_cols) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ (grid_rows <= 100) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ (grid_cols <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 10) ” &&
  “ (((@Zlength (List Int)) (rows)) = grid_rows) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1))) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < grid_rows) ” &&
  “ ((0 : Int) <= (sum + ((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))))) ” &&
  “ ((sum + ((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))) <= (j + 1)) ” &&
  “ ((0 : Int) <= out) ” &&
  “ (out <= (i * grid_cols)) ”
  &&  (intArray2.full grid grid_rows grid_cols rows)
) ∨
(
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (j < grid_cols)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= grid_cols)) (PreH6 : ((0 : Int) <= grid_rows)) (PreH7 : (grid_rows <= 100)) (PreH8 : ((0 : Int) <= grid_cols)) (PreH9 : (grid_cols <= 100)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 10)) (PreH12 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH14 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH15 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < grid_rows)) (PreH18 : ((0 : Int) <= sum)) (PreH19 : (sum <= j)) (PreH20 : ((0 : Int) <= out)) (PreH21 : (out <= (i * grid_cols))) ,
  (((grid + (((i * grid_cols) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0 : Int) grid_cols (Znth i rows __default))
  ** (intArray2.missing_i grid i (0 : Int) grid_rows grid_cols rows)
|--
  “ ((sum + ((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))) <= (j + 1)) ” &&
  “ ((0 : Int) <= (sum + ((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))))) ”
  &&  (intArray2.full grid grid_rows grid_cols rows)
)

noncomputable def max_fill_array2_entail_wit_3_split_goal_1 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (j < grid_cols)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= grid_cols)) (PreH6 : ((0 : Int) <= grid_rows)) (PreH7 : (grid_rows <= 100)) (PreH8 : ((0 : Int) <= grid_cols)) (PreH9 : (grid_cols <= 100)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 10)) (PreH12 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH14 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH15 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < grid_rows)) (PreH18 : ((0 : Int) <= sum)) (PreH19 : (sum <= j)) (PreH20 : ((0 : Int) <= out)) (PreH21 : (out <= (i * grid_cols))) ,
  (((grid + (((i * grid_cols) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0 : Int) grid_cols (Znth i rows __default))
  ** (intArray2.missing_i grid i (0 : Int) grid_rows grid_cols rows)
|--
  “ ((sum + ((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))) <= (j + 1)) ”

noncomputable def max_fill_array2_entail_wit_3_split_goal_2 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (j < grid_cols)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= grid_cols)) (PreH6 : ((0 : Int) <= grid_rows)) (PreH7 : (grid_rows <= 100)) (PreH8 : ((0 : Int) <= grid_cols)) (PreH9 : (grid_cols <= 100)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 10)) (PreH12 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH14 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH15 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < grid_rows)) (PreH18 : ((0 : Int) <= sum)) (PreH19 : (sum <= j)) (PreH20 : ((0 : Int) <= out)) (PreH21 : (out <= (i * grid_cols))) ,
  (((grid + (((i * grid_cols) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0 : Int) grid_cols (Znth i rows __default))
  ** (intArray2.missing_i grid i (0 : Int) grid_rows grid_cols rows)
|--
  “ ((0 : Int) <= (sum + ((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))))) ”

noncomputable def max_fill_array2_entail_wit_3_split_goal_spatial : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (j < grid_cols)) (PreH4 : ((0 : Int) <= j)) (PreH5 : (j <= grid_cols)) (PreH6 : ((0 : Int) <= grid_rows)) (PreH7 : (grid_rows <= 100)) (PreH8 : ((0 : Int) <= grid_cols)) (PreH9 : (grid_cols <= 100)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 10)) (PreH12 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH14 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH15 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < grid_rows)) (PreH18 : ((0 : Int) <= sum)) (PreH19 : (sum <= j)) (PreH20 : ((0 : Int) <= out)) (PreH21 : (out <= (i * grid_cols))) ,
  (((grid + (((i * grid_cols) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0 : Int) grid_cols (Znth i rows __default))
  ** (intArray2.missing_i grid i (0 : Int) grid_rows grid_cols rows)
|--
  (intArray2.full grid grid_rows grid_cols rows)

noncomputable def max_fill_array2_entail_wit_4_1 : Prop :=
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= grid_rows) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ (grid_rows <= 100) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ (grid_cols <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 10) ” &&
  “ (((@Zlength (List Int)) (rows)) = grid_rows) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1))) ” &&
  “ ((0 : Int) <= (out + ((Z.quot (sum - 1) capacity) + 1))) ” &&
  “ ((out + ((Z.quot (sum - 1) capacity) + 1)) <= ((i + 1) * grid_cols)) ”
  &&  (intArray2.full grid grid_rows grid_cols rows)
) ∨
(
forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  TT && emp 
|--
  “ ((out + ((Z.quot (sum - 1) capacity) + 1)) <= ((i + 1) * grid_cols)) ” &&
  “ ((0 : Int) <= (out + ((Z.quot (sum - 1) capacity) + 1))) ”
  &&  emp
)

noncomputable def max_fill_array2_entail_wit_4_1_split_goal_1 : Prop :=
  forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((out + ((Z.quot (sum - 1) capacity) + 1)) <= ((i + 1) * grid_cols))

noncomputable def max_fill_array2_entail_wit_4_1_split_goal_2 : Prop :=
  forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum > (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  ((0 : Int) <= (out + ((Z.quot (sum - 1) capacity) + 1)))

noncomputable def max_fill_array2_entail_wit_4_2 : Prop :=
  (
forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum <= (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  (intArray2.full grid grid_rows grid_cols rows)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= grid_rows) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ (grid_rows <= 100) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ (grid_cols <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 10) ” &&
  “ (((@Zlength (List Int)) (rows)) = grid_rows) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1))) ” &&
  “ ((0 : Int) <= out) ” &&
  “ (out <= ((i + 1) * grid_cols)) ”
  &&  (intArray2.full grid grid_rows grid_cols rows)
) ∨
(
forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum <= (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  TT && emp 
|--
  “ (out <= ((i + 1) * grid_cols)) ”
  &&  emp
)

noncomputable def max_fill_array2_entail_wit_4_2_split_goal_1 : Prop :=
  forall (rows : (List (List Int))) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (sum <= (0 : Int))) (PreH2 : (j >= grid_cols)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : ((0 : Int) <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : ((0 : Int) <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < grid_rows)) (PreH17 : ((0 : Int) <= sum)) (PreH18 : (sum <= j)) (PreH19 : ((0 : Int) <= out)) (PreH20 : (out <= (i * grid_cols))) ,
  (out <= ((i + 1) * grid_cols))

noncomputable def max_fill_array2_return_wit_1 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (i : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= grid_rows)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : ((0 : Int) <= out)) (PreH14 : (out <= (i * grid_cols))) ,
  (intArray2.full grid grid_rows grid_cols rows)
|--
  (intArray2.full grid grid_rows grid_cols rows)

noncomputable def max_fill_array2_partial_solve_wit_1 : Prop :=
  forall (rows : (List (List Int))) (grid : Int) (grid_rows : Int) (grid_cols : Int) (capacity : Int) (j : Int) (i : Int) (sum : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < grid_cols)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : ((0 : Int) <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : ((0 : Int) <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (List Int)) (rows)) = grid_rows)) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols))) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1)))) (PreH13 : (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < grid_rows)) (PreH16 : ((0 : Int) <= sum)) (PreH17 : (sum <= j)) (PreH18 : ((0 : Int) <= out)) (PreH19 : (out <= (i * grid_cols))) ,
  (intArray2.full grid grid_rows grid_cols rows)
|--
  “ (j < grid_cols) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= grid_cols) ” &&
  “ ((0 : Int) <= grid_rows) ” &&
  “ (grid_rows <= 100) ” &&
  “ ((0 : Int) <= grid_cols) ” &&
  “ (grid_cols <= 100) ” &&
  “ (1 <= capacity) ” &&
  “ (capacity <= 10) ” &&
  “ (((@Zlength (List Int)) (rows)) = grid_rows) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < grid_rows)) -> (((@Zlength Int) ((Znth r rows __default))) = grid_cols)) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < grid_rows)) ∧ ((0 : Int) <= c)) ∧ (c < grid_cols)) -> (((0 : Int) <= (Znth c (Znth r rows __default) (0 : Int))) ∧ ((Znth c (Znth r rows __default) (0 : Int)) <= 1))) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (i) (rows) ((@List.nil Int))))) = grid_cols) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < grid_rows) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= j) ” &&
  “ ((0 : Int) <= out) ” &&
  “ (out <= (i * grid_cols)) ”
  &&  (((grid + (((i * grid_cols) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0 : Int) grid_cols (Znth i rows __default))
  ** (intArray2.missing_i grid i (0 : Int) grid_rows grid_cols rows)


structure VC_Correct : Type where
  proof_of_max_fill_array2_safety_wit_1 : max_fill_array2_safety_wit_1
  proof_of_max_fill_array2_safety_wit_2 : max_fill_array2_safety_wit_2
  proof_of_max_fill_array2_safety_wit_3 : max_fill_array2_safety_wit_3
  proof_of_max_fill_array2_safety_wit_4 : max_fill_array2_safety_wit_4
  proof_of_max_fill_array2_safety_wit_5 : max_fill_array2_safety_wit_5
  proof_of_max_fill_array2_safety_wit_6 : max_fill_array2_safety_wit_6
  proof_of_max_fill_array2_safety_wit_8 : max_fill_array2_safety_wit_8
  proof_of_max_fill_array2_safety_wit_9 : max_fill_array2_safety_wit_9
  proof_of_max_fill_array2_safety_wit_12 : max_fill_array2_safety_wit_12
  proof_of_max_fill_array2_safety_wit_13 : max_fill_array2_safety_wit_13
  proof_of_max_fill_array2_safety_wit_14 : max_fill_array2_safety_wit_14
  proof_of_max_fill_array2_safety_wit_15 : max_fill_array2_safety_wit_15
  proof_of_max_fill_array2_safety_wit_16 : max_fill_array2_safety_wit_16
  proof_of_max_fill_array2_safety_wit_17 : max_fill_array2_safety_wit_17
  proof_of_max_fill_array2_safety_wit_18 : max_fill_array2_safety_wit_18
  proof_of_max_fill_array2_safety_wit_19 : max_fill_array2_safety_wit_19
  proof_of_max_fill_array2_entail_wit_1 : max_fill_array2_entail_wit_1
  proof_of_max_fill_array2_return_wit_1 : max_fill_array2_return_wit_1
  proof_of_max_fill_array2_partial_solve_wit_1 : max_fill_array2_partial_solve_wit_1
  proof_of_max_fill_array2_safety_wit_7 : max_fill_array2_safety_wit_7
  proof_of_max_fill_array2_safety_wit_10 : max_fill_array2_safety_wit_10
  proof_of_max_fill_array2_safety_wit_11 : max_fill_array2_safety_wit_11
  proof_of_max_fill_array2_entail_wit_2 : max_fill_array2_entail_wit_2
  proof_of_max_fill_array2_entail_wit_3 : max_fill_array2_entail_wit_3
  proof_of_max_fill_array2_entail_wit_4_1 : max_fill_array2_entail_wit_4_1
  proof_of_max_fill_array2_entail_wit_4_2 : max_fill_array2_entail_wit_4_2

end SimpleC.EE.QCP_demos_LLM.IntArray2D_goal
