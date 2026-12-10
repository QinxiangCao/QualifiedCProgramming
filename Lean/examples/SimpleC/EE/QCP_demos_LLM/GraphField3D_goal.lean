import SimpleC.SL.LeanPrinterPrelude


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.GraphField3D_goal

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

noncomputable def touch_plane_safety_wit_1 : Prop :=
  forall (plane_rows : (List (List Int))) (plane : Int) (rows_count : Int) (cols_count : Int) ,
forall (PreH1 : (rows_count = 3)) (PreH2 : (cols_count = 4)) (PreH3 : (((@Zlength (List Int)) (plane_rows)) = 3)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "plane" ) )) # Ptr |-> (plane))
  ** ((( &( "rows_count" ) )) # Int |-> (rows_count))
  ** ((( &( "cols_count" ) )) # Int |-> (cols_count))
  ** (intArray2.full plane 3 4 plane_rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def touch_plane_safety_wit_2 : Prop :=
  forall (plane_rows : (List (List Int))) (plane : Int) (rows_count : Int) (cols_count : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i <= 3)) (PreH3 : (rows_count = 3)) (PreH4 : (cols_count = 4)) (PreH5 : (((@Zlength (List Int)) (plane_rows)) = 3)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "plane" ) )) # Ptr |-> (plane))
  ** ((( &( "rows_count" ) )) # Int |-> (rows_count))
  ** ((( &( "cols_count" ) )) # Int |-> (cols_count))
  ** (intArray2.full plane 3 4 plane_rows)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def touch_plane_safety_wit_3 : Prop :=
  forall (plane_rows : (List (List Int))) (plane : Int) (rows_count : Int) (cols_count : Int) (i : Int) ,
forall (PreH1 : (i < 3)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 3)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (List Int)) (plane_rows)) = 3)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "plane" ) )) # Ptr |-> (plane))
  ** ((( &( "rows_count" ) )) # Int |-> (rows_count))
  ** ((( &( "cols_count" ) )) # Int |-> (cols_count))
  ** (intArray2.full plane 3 4 plane_rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def touch_plane_safety_wit_4 : Prop :=
  forall (plane_rows : (List (List Int))) (plane : Int) (rows_count : Int) (cols_count : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j <= 4)) (PreH3 : (rows_count = 3)) (PreH4 : (cols_count = 4)) (PreH5 : (((@Zlength (List Int)) (plane_rows)) = 3)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < 3)) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "plane" ) )) # Ptr |-> (plane))
  ** ((( &( "rows_count" ) )) # Int |-> (rows_count))
  ** ((( &( "cols_count" ) )) # Int |-> (cols_count))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full plane 3 4 plane_rows)
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def touch_plane_safety_wit_5 : Prop :=
  forall (plane_rows : (List (List Int))) (plane : Int) (rows_count : Int) (cols_count : Int) (j : Int) (i : Int) ,
forall (PreH1 : (j < 4)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 4)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (List Int)) (plane_rows)) = 3)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < 3)) ,
  (intArray2.full plane 3 4 plane_rows)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "plane" ) )) # Ptr |-> (plane))
  ** ((( &( "rows_count" ) )) # Int |-> (rows_count))
  ** ((( &( "cols_count" ) )) # Int |-> (cols_count))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def touch_plane_safety_wit_6 : Prop :=
  forall (plane_rows : (List (List Int))) (plane : Int) (rows_count : Int) (cols_count : Int) (j : Int) (i : Int) ,
forall (PreH1 : (j < 4)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 4)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (List Int)) (plane_rows)) = 3)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < 3)) ,
  (intArray2.full plane 3 4 plane_rows)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "plane" ) )) # Ptr |-> (plane))
  ** ((( &( "rows_count" ) )) # Int |-> (rows_count))
  ** ((( &( "cols_count" ) )) # Int |-> (cols_count))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def touch_plane_safety_wit_7 : Prop :=
  forall (plane_rows : (List (List Int))) (plane : Int) (rows_count : Int) (cols_count : Int) (j : Int) (i : Int) ,
forall (PreH1 : (j >= 4)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 4)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (List Int)) (plane_rows)) = 3)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < 3)) ,
  ((( &( "plane" ) )) # Ptr |-> (plane))
  ** ((( &( "rows_count" ) )) # Int |-> (rows_count))
  ** ((( &( "cols_count" ) )) # Int |-> (cols_count))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full plane 3 4 plane_rows)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def touch_plane_safety_wit_8 : Prop :=
  forall (plane_rows : (List (List Int))) (plane : Int) (rows_count : Int) (cols_count : Int) (j : Int) (i : Int) ,
forall (PreH1 : (j >= 4)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 4)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (List Int)) (plane_rows)) = 3)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < 3)) ,
  ((( &( "plane" ) )) # Ptr |-> (plane))
  ** ((( &( "rows_count" ) )) # Int |-> (rows_count))
  ** ((( &( "cols_count" ) )) # Int |-> (cols_count))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full plane 3 4 plane_rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def touch_plane_entail_wit_1 : Prop :=
  forall (plane_rows : (List (List Int))) (plane : Int) (rows_count : Int) (cols_count : Int) ,
forall (PreH1 : (rows_count = 3)) (PreH2 : (cols_count = 4)) (PreH3 : (((@Zlength (List Int)) (plane_rows)) = 3)) ,
  (intArray2.full plane 3 4 plane_rows)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 3) ” &&
  “ (rows_count = 3) ” &&
  “ (cols_count = 4) ” &&
  “ (((@Zlength (List Int)) (plane_rows)) = 3) ”
  &&  (intArray2.full plane 3 4 plane_rows)

noncomputable def touch_plane_entail_wit_2 : Prop :=
  forall (plane_rows : (List (List Int))) (plane : Int) (rows_count : Int) (cols_count : Int) (i : Int) ,
forall (PreH1 : (i < 3)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 3)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (List Int)) (plane_rows)) = 3)) ,
  (intArray2.full plane 3 4 plane_rows)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 4) ” &&
  “ (rows_count = 3) ” &&
  “ (cols_count = 4) ” &&
  “ (((@Zlength (List Int)) (plane_rows)) = 3) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ”
  &&  (intArray2.full plane 3 4 plane_rows)

noncomputable def touch_plane_entail_wit_3 : Prop :=
  forall (plane_rows : (List (List Int))) (plane : Int) (rows_count : Int) (cols_count : Int) (j : Int) (i : Int) ,
forall (PreH1 : (j < 4)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 4)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (List Int)) (plane_rows)) = 3)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < 3)) ,
  (intArray2.full plane 3 4 plane_rows)
|--
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= 4) ” &&
  “ (rows_count = 3) ” &&
  “ (cols_count = 4) ” &&
  “ (((@Zlength (List Int)) (plane_rows)) = 3) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ”
  &&  (intArray2.full plane 3 4 plane_rows)

noncomputable def touch_plane_entail_wit_4 : Prop :=
  forall (plane_rows : (List (List Int))) (plane : Int) (rows_count : Int) (cols_count : Int) (j : Int) (i : Int) ,
forall (PreH1 : (j >= 4)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 4)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (List Int)) (plane_rows)) = 3)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < 3)) ,
  (intArray2.full plane 3 4 plane_rows)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= 3) ” &&
  “ (rows_count = 3) ” &&
  “ (cols_count = 4) ” &&
  “ (((@Zlength (List Int)) (plane_rows)) = 3) ”
  &&  (intArray2.full plane 3 4 plane_rows)

noncomputable def touch_plane_return_wit_1 : Prop :=
  forall (plane_rows : (List (List Int))) (plane : Int) (rows_count : Int) (cols_count : Int) (i : Int) ,
forall (PreH1 : (i >= 3)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 3)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (List Int)) (plane_rows)) = 3)) ,
  (intArray2.full plane 3 4 plane_rows)
|--
  (intArray2.full plane 3 4 plane_rows)

noncomputable def touch_plane_partial_solve_wit_1 : Prop :=
  forall (plane_rows : (List (List Int))) (plane : Int) (rows_count : Int) (cols_count : Int) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < 4)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 4)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (List Int)) (plane_rows)) = 3)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < 3)) ,
  (intArray2.full plane 3 4 plane_rows)
|--
  “ (j < 4) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= 4) ” &&
  “ (rows_count = 3) ” &&
  “ (cols_count = 4) ” &&
  “ (((@Zlength (List Int)) (plane_rows)) = 3) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 3) ”
  &&  ((((plane + (i * (sizeof(INT) * 4))) + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i plane_rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (plane + (i * (sizeof(INT) * 4))) j (0 : Int) 4 (Znth i plane_rows __default))
  ** (intArray2.missing_i plane i (0 : Int) 3 4 plane_rows)

noncomputable def touch_graph_direct_safety_wit_1 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) ,
forall (PreH1 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def touch_graph_direct_safety_wit_2 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i <= 2)) (PreH3 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def touch_graph_direct_safety_wit_3 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (i : Int) ,
forall (PreH1 : (i < 2)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 2)) (PreH4 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def touch_graph_direct_safety_wit_4 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= j)) (PreH2 : (j <= 3)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < 2)) (PreH5 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def touch_graph_direct_safety_wit_5 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (j : Int) (i : Int) ,
forall (PreH1 : (j < 3)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 3)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < 2)) (PreH6 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def touch_graph_direct_safety_wit_6 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (k : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= k)) (PreH2 : (k <= 4)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < 2)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < 3)) (PreH7 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def touch_graph_direct_safety_wit_7 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (k : Int) (i : Int) (j : Int) ,
forall (PreH1 : (k < 4)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 4)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < 2)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j < 3)) (PreH8 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "box" ) )) # Ptr |-> (box))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def touch_graph_direct_safety_wit_8 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (k : Int) (i : Int) (j : Int) ,
forall (PreH1 : (k < 4)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 4)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < 2)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j < 3)) (PreH8 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "box" ) )) # Ptr |-> (box))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def touch_graph_direct_safety_wit_9 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (k : Int) (i : Int) (j : Int) ,
forall (PreH1 : (k >= 4)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 4)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < 2)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j < 3)) (PreH8 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def touch_graph_direct_safety_wit_10 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (k : Int) (i : Int) (j : Int) ,
forall (PreH1 : (k >= 4)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 4)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < 2)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j < 3)) (PreH8 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def touch_graph_direct_safety_wit_11 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (j : Int) (i : Int) ,
forall (PreH1 : (j >= 3)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 3)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < 2)) (PreH6 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def touch_graph_direct_safety_wit_12 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (j : Int) (i : Int) ,
forall (PreH1 : (j >= 3)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 3)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < 2)) (PreH6 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def touch_graph_direct_entail_wit_1 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) ,
forall (PreH1 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2) ” &&
  “ (((@Zlength (List (List Int))) (cubes)) = 2) ”
  &&  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)

noncomputable def touch_graph_direct_entail_wit_2 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (i : Int) ,
forall (PreH1 : (i < 2)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 2)) (PreH4 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 3) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 2) ” &&
  “ (((@Zlength (List (List Int))) (cubes)) = 2) ”
  &&  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)

noncomputable def touch_graph_direct_entail_wit_3 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (j : Int) (i : Int) ,
forall (PreH1 : (j < 3)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 3)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < 2)) (PreH6 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 4) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 2) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 3) ” &&
  “ (((@Zlength (List (List Int))) (cubes)) = 2) ”
  &&  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)

noncomputable def touch_graph_direct_entail_wit_4 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (k : Int) (i : Int) (j : Int) ,
forall (PreH1 : (k < 4)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 4)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < 2)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j < 3)) (PreH8 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= 4) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 2) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 3) ” &&
  “ (((@Zlength (List (List Int))) (cubes)) = 2) ”
  &&  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)

noncomputable def touch_graph_direct_entail_wit_5 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (k : Int) (i : Int) (j : Int) ,
forall (PreH1 : (k >= 4)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 4)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < 2)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j < 3)) (PreH8 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= 3) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 2) ” &&
  “ (((@Zlength (List (List Int))) (cubes)) = 2) ”
  &&  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)

noncomputable def touch_graph_direct_entail_wit_6 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (j : Int) (i : Int) ,
forall (PreH1 : (j >= 3)) (PreH2 : ((0 : Int) <= j)) (PreH3 : (j <= 3)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < 2)) (PreH6 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= 2) ” &&
  “ (((@Zlength (List (List Int))) (cubes)) = 2) ”
  &&  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)

noncomputable def touch_graph_direct_return_wit_1 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (i : Int) ,
forall (PreH1 : (i >= 2)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 2)) (PreH4 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)

noncomputable def touch_graph_direct_partial_solve_wit_1 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List (List Int))),
forall (__default_2 : (List Int)),
forall (PreH1 : (k < 4)) (PreH2 : ((0 : Int) <= k)) (PreH3 : (k <= 4)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < 2)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j < 3)) (PreH8 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ (k < 4) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 4) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 2) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 3) ” &&
  “ (((@Zlength (List (List Int))) (cubes)) = 2) ”
  &&  (((((&((box # "GraphBox")  ->ₛ "graph") + (i * ((sizeof(INT) * 4) * 3))) + (j * (sizeof(INT) * 4))) + (k * sizeof(INT)))) # Int |-> (((@Znth Int) (k) ((Znth j (Znth i cubes __default) __default_2)) ((0 : Int)))))
  ** (intArray.missing_i ((&((box # "GraphBox")  ->ₛ "graph") + (i * ((sizeof(INT) * 4) * 3))) + (j * (sizeof(INT) * 4))) k (0 : Int) 4 (Znth j (Znth i cubes __default) __default_2))
  ** (intArray2.missing_i (&((box # "GraphBox")  ->ₛ "graph") + (i * ((sizeof(INT) * 4) * 3))) j (0 : Int) 3 4 (Znth i cubes __default))
  ** (intArray3.missing_i &((box # "GraphBox")  ->ₛ "graph") i (0 : Int) 2 3 4 cubes)

noncomputable def touch_graph_plane_safety_wit_1 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (layer : Int) ,
forall (PreH1 : ((0 : Int) <= layer)) (PreH2 : (layer < 2)) (PreH3 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "plane" ) )) # Ptr |->_)
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** ((( &( "layer" ) )) # Int |-> (layer))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def touch_graph_plane_safety_wit_2 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (layer : Int) ,
forall (PreH1 : ((0 : Int) <= layer)) (PreH2 : (layer < 2)) (PreH3 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "plane" ) )) # Ptr |-> (((&((box # "GraphBox")  ->ₛ "graph") + (layer * ((sizeof(INT) * 4) * 3))) + ((0 : Int) * (sizeof(INT) * 4)))))
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** ((( &( "layer" ) )) # Int |-> (layer))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def touch_graph_plane_safety_wit_3 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (layer : Int) ,
forall (PreH1 : ((0 : Int) <= layer)) (PreH2 : (layer < 2)) (PreH3 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "plane" ) )) # Ptr |-> (((&((box # "GraphBox")  ->ₛ "graph") + (layer * ((sizeof(INT) * 4) * 3))) + ((0 : Int) * (sizeof(INT) * 4)))))
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** ((( &( "layer" ) )) # Int |-> (layer))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def touch_graph_plane_return_wit_1 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (layer : Int) ,
forall (PreH1 : ((0 : Int) <= layer)) (PreH2 : (layer < 2)) (PreH3 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)

noncomputable def touch_graph_plane_partial_solve_wit_1_pure : Prop :=
  (
forall (cubes : (List (List (List Int)))) (box : Int) (layer : Int) ,
forall (__default : (List (List Int))),
forall (PreH1 : ((0 : Int) <= layer)) (PreH2 : (layer < 2)) (PreH3 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "plane" ) )) # Ptr |-> (((&((box # "GraphBox")  ->ₛ "graph") + (layer * ((sizeof(INT) * 4) * 3))) + ((0 : Int) * (sizeof(INT) * 4)))))
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** ((( &( "layer" ) )) # Int |-> (layer))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ (((@Zlength (List Int)) ((Znth layer cubes __default))) = 3) ”
) ∨
(
forall (cubes : (List (List (List Int)))) (box : Int) (layer : Int) ,
forall (__default : (List (List Int))),
forall (PreH1 : (layer <= INT_MAX)) (PreH2 : (layer >= INT_MIN)) (PreH3 : ((0 : Int) <= layer)) (PreH4 : (layer < 2)) (PreH5 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "plane" ) )) # Ptr |-> (((&((box # "GraphBox")  ->ₛ "graph") + (layer * ((sizeof(INT) * 4) * 3))) + ((0 : Int) * (sizeof(INT) * 4)))))
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** ((( &( "layer" ) )) # Int |-> (layer))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ (((@Zlength (List Int)) ((Znth layer cubes __default))) = 3) ”
)

noncomputable def touch_graph_plane_partial_solve_wit_1_pure_split_goal_1 : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (layer : Int) ,
forall (__default : (List (List Int))),
forall (PreH1 : (layer <= INT_MAX)) (PreH2 : (layer >= INT_MIN)) (PreH3 : ((0 : Int) <= layer)) (PreH4 : (layer < 2)) (PreH5 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  ((( &( "plane" ) )) # Ptr |-> (((&((box # "GraphBox")  ->ₛ "graph") + (layer * ((sizeof(INT) * 4) * 3))) + ((0 : Int) * (sizeof(INT) * 4)))))
  ** ((( &( "box" ) )) # Ptr |-> (box))
  ** ((( &( "layer" ) )) # Int |-> (layer))
  ** (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ (((@Zlength (List Int)) ((Znth layer cubes __default))) = 3) ”

noncomputable def touch_graph_plane_partial_solve_wit_1_aux : Prop :=
  forall (cubes : (List (List (List Int)))) (box : Int) (layer : Int) ,
forall (__default : (List (List Int))),
forall (PreH1 : ((0 : Int) <= layer)) (PreH2 : (layer < 2)) (PreH3 : (((@Zlength (List (List Int))) (cubes)) = 2)) ,
  (intArray3.full &((box # "GraphBox")  ->ₛ "graph") 2 3 4 cubes)
|--
  “ (3 = 3) ” &&
  “ (4 = 4) ” &&
  “ (((@Zlength (List Int)) ((Znth layer cubes __default))) = 3) ” &&
  “ ((0 : Int) <= layer) ” &&
  “ (layer < 2) ” &&
  “ (((@Zlength (List (List Int))) (cubes)) = 2) ”
  &&  (intArray2.full ((&((box # "GraphBox")  ->ₛ "graph") + (layer * ((sizeof(INT) * 4) * 3))) + ((0 : Int) * (sizeof(INT) * 4))) 3 4 (Znth layer cubes __default))
  ** (intArray3.missing_i &((box # "GraphBox")  ->ₛ "graph") layer (0 : Int) 2 3 4 cubes)

noncomputable def touch_graph_plane_partial_solve_wit_1 : Prop := touch_graph_plane_partial_solve_wit_1_pure -> touch_graph_plane_partial_solve_wit_1_aux


structure VC_Correct : Type where
  proof_of_touch_plane_safety_wit_1 : touch_plane_safety_wit_1
  proof_of_touch_plane_safety_wit_2 : touch_plane_safety_wit_2
  proof_of_touch_plane_safety_wit_3 : touch_plane_safety_wit_3
  proof_of_touch_plane_safety_wit_4 : touch_plane_safety_wit_4
  proof_of_touch_plane_safety_wit_5 : touch_plane_safety_wit_5
  proof_of_touch_plane_safety_wit_6 : touch_plane_safety_wit_6
  proof_of_touch_plane_safety_wit_7 : touch_plane_safety_wit_7
  proof_of_touch_plane_safety_wit_8 : touch_plane_safety_wit_8
  proof_of_touch_plane_entail_wit_1 : touch_plane_entail_wit_1
  proof_of_touch_plane_entail_wit_2 : touch_plane_entail_wit_2
  proof_of_touch_plane_entail_wit_3 : touch_plane_entail_wit_3
  proof_of_touch_plane_entail_wit_4 : touch_plane_entail_wit_4
  proof_of_touch_plane_return_wit_1 : touch_plane_return_wit_1
  proof_of_touch_plane_partial_solve_wit_1 : touch_plane_partial_solve_wit_1
  proof_of_touch_graph_direct_safety_wit_1 : touch_graph_direct_safety_wit_1
  proof_of_touch_graph_direct_safety_wit_2 : touch_graph_direct_safety_wit_2
  proof_of_touch_graph_direct_safety_wit_3 : touch_graph_direct_safety_wit_3
  proof_of_touch_graph_direct_safety_wit_4 : touch_graph_direct_safety_wit_4
  proof_of_touch_graph_direct_safety_wit_5 : touch_graph_direct_safety_wit_5
  proof_of_touch_graph_direct_safety_wit_6 : touch_graph_direct_safety_wit_6
  proof_of_touch_graph_direct_safety_wit_7 : touch_graph_direct_safety_wit_7
  proof_of_touch_graph_direct_safety_wit_8 : touch_graph_direct_safety_wit_8
  proof_of_touch_graph_direct_safety_wit_9 : touch_graph_direct_safety_wit_9
  proof_of_touch_graph_direct_safety_wit_10 : touch_graph_direct_safety_wit_10
  proof_of_touch_graph_direct_safety_wit_11 : touch_graph_direct_safety_wit_11
  proof_of_touch_graph_direct_safety_wit_12 : touch_graph_direct_safety_wit_12
  proof_of_touch_graph_direct_entail_wit_1 : touch_graph_direct_entail_wit_1
  proof_of_touch_graph_direct_entail_wit_2 : touch_graph_direct_entail_wit_2
  proof_of_touch_graph_direct_entail_wit_3 : touch_graph_direct_entail_wit_3
  proof_of_touch_graph_direct_entail_wit_4 : touch_graph_direct_entail_wit_4
  proof_of_touch_graph_direct_entail_wit_5 : touch_graph_direct_entail_wit_5
  proof_of_touch_graph_direct_entail_wit_6 : touch_graph_direct_entail_wit_6
  proof_of_touch_graph_direct_return_wit_1 : touch_graph_direct_return_wit_1
  proof_of_touch_graph_direct_partial_solve_wit_1 : touch_graph_direct_partial_solve_wit_1
  proof_of_touch_graph_plane_safety_wit_1 : touch_graph_plane_safety_wit_1
  proof_of_touch_graph_plane_safety_wit_2 : touch_graph_plane_safety_wit_2
  proof_of_touch_graph_plane_safety_wit_3 : touch_graph_plane_safety_wit_3
  proof_of_touch_graph_plane_return_wit_1 : touch_graph_plane_return_wit_1
  proof_of_touch_graph_plane_partial_solve_wit_1 : touch_graph_plane_partial_solve_wit_1
  proof_of_touch_graph_plane_partial_solve_wit_1_pure : touch_graph_plane_partial_solve_wit_1_pure

end SimpleC.EE.QCP_demos_LLM.GraphField3D_goal
