import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P005_707A_brains_photos_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P005_707A_brains_photos_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P005_707A_brains_photos_lib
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

noncomputable def solver_safety_wit_1 : Prop :=
  forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (n = ((@Zlength (List Int)) (photo)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i photo __default))) = m))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((Znth j (Znth i photo __default) (0 : Int)) = 67) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 77)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 89)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 87)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 71)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 66))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full px (n * m) ((@List.flatten Int) (photo)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength (List Int)) (photo)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH8 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n * m))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full px (n * m) ((@List.flatten Int) (photo)))
|--
  “ ((n * m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n * m)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < (n * m))) (PreH2 : (n = ((@Zlength (List Int)) (photo)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH9 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n * m))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (67 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 67) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67)) (PreH2 : (i < (n * m))) (PreH3 : (n = ((@Zlength (List Int)) (photo)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH10 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n * m))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (77 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 77) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) (PreH2 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67)) (PreH3 : (i < (n * m))) (PreH4 : (n = ((@Zlength (List Int)) (photo)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH11 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n * m))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (89 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 89) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) = 77)) (PreH2 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67)) (PreH3 : (i < (n * m))) (PreH4 : (n = ((@Zlength (List Int)) (photo)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH11 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n * m))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) = 67)) (PreH2 : (i < (n * m))) (PreH3 : (n = ((@Zlength (List Int)) (photo)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH10 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n * m))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) = 89)) (PreH2 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) (PreH3 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67)) (PreH4 : (i < (n * m))) (PreH5 : (n = ((@Zlength (List Int)) (photo)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH12 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n * m))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= (n * m))) (PreH2 : (n = ((@Zlength (List Int)) (photo)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH9 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n * m))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (charArray.full px (n * m) ((@List.flatten Int) (photo)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)) (PreH2 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) (PreH3 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67)) (PreH4 : (i < (n * m))) (PreH5 : (n = ((@Zlength (List Int)) (photo)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH12 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n * m))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (n = ((@Zlength (List Int)) (photo)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i photo __default))) = m))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((Znth j (Znth i photo __default) (0 : Int)) = 67) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 77)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 89)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 87)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 71)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 66))))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
|--
  “ (n = ((@Zlength (List Int)) (photo))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m)) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66)))) ” &&
  “ (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89))) ”
  &&  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
) ∨
(
forall (photo : (List (List Int))) (n : Int) (m : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (n = ((@Zlength (List Int)) (photo)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i photo __default))) = m))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((Znth j (Znth i photo __default) (0 : Int)) = 67) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 77)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 89)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 87)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 71)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 66))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89))) ” &&
  “ (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (photo : (List (List Int))) (n : Int) (m : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (n = ((@Zlength (List Int)) (photo)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i photo __default))) = m))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((Znth j (Znth i photo __default) (0 : Int)) = 67) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 77)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 89)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 87)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 71)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 66))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))

noncomputable def solver_entail_wit_1_split_goal_2 : Prop :=
  forall (photo : (List (List Int))) (n : Int) (m : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (n = ((@Zlength (List Int)) (photo)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i photo __default))) = m))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> (((((((Znth j (Znth i photo __default) (0 : Int)) = 67) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 77)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 89)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 87)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 71)) ∨ ((Znth j (Znth i photo __default) (0 : Int)) = 66))))) ,
  (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)) (PreH2 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) (PreH3 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67)) (PreH4 : (i < (n * m))) (PreH5 : (n = ((@Zlength (List Int)) (photo)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH12 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n * m))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
|--
  “ (n = ((@Zlength (List Int)) (photo))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m)) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66)))) ” &&
  “ (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89))) ”
  &&  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
) ∨
(
forall (photo : (List (List Int))) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)) (PreH2 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) (PreH3 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67)) (PreH4 : (i < (n * m))) (PreH5 : (n = ((@Zlength (List Int)) (photo)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH12 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n * m))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (photo : (List (List Int))) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)) (PreH2 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) (PreH3 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67)) (PreH4 : (i < (n * m))) (PreH5 : (n = ((@Zlength (List Int)) (photo)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH12 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n * m))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= (n * m))) (PreH2 : (n = ((@Zlength (List Int)) (photo)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH9 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n * m))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
|--
  EX out : Bool,
  “ (Spec photo out) ” &&
  “ (SolverReturnBridge out (0 : Int)) ”
  &&  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
) ∨
(
forall (photo : (List (List Int))) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= (n * m))) (PreH2 : (n = ((@Zlength (List Int)) (photo)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH9 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n * m))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  TT && emp 
|--
  EX out : Bool,
  “ (Spec photo out) ” &&
  “ (SolverReturnBridge out (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) = 77)) (PreH2 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67)) (PreH3 : (i < (n * m))) (PreH4 : (n = ((@Zlength (List Int)) (photo)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH11 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n * m))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
|--
  EX out : Bool,
  “ (Spec photo out) ” &&
  “ (SolverReturnBridge out 1) ”
  &&  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
) ∨
(
forall (photo : (List (List Int))) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) = 77)) (PreH2 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67)) (PreH3 : (i < (n * m))) (PreH4 : (n = ((@Zlength (List Int)) (photo)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH11 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n * m))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  TT && emp 
|--
  EX out : Bool,
  “ (Spec photo out) ” &&
  “ (SolverReturnBridge out 1) ”
  &&  emp
)

noncomputable def solver_return_wit_3 : Prop :=
  (
forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) = 67)) (PreH2 : (i < (n * m))) (PreH3 : (n = ((@Zlength (List Int)) (photo)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH10 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n * m))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
|--
  EX out : Bool,
  “ (Spec photo out) ” &&
  “ (SolverReturnBridge out 1) ”
  &&  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
) ∨
(
forall (photo : (List (List Int))) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) = 67)) (PreH2 : (i < (n * m))) (PreH3 : (n = ((@Zlength (List Int)) (photo)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH10 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n * m))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  TT && emp 
|--
  EX out : Bool,
  “ (Spec photo out) ” &&
  “ (SolverReturnBridge out 1) ”
  &&  emp
)

noncomputable def solver_return_wit_4 : Prop :=
  (
forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) = 89)) (PreH2 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) (PreH3 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67)) (PreH4 : (i < (n * m))) (PreH5 : (n = ((@Zlength (List Int)) (photo)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH12 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n * m))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
|--
  EX out : Bool,
  “ (Spec photo out) ” &&
  “ (SolverReturnBridge out 1) ”
  &&  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
) ∨
(
forall (photo : (List (List Int))) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) = 89)) (PreH2 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) (PreH3 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67)) (PreH4 : (i < (n * m))) (PreH5 : (n = ((@Zlength (List Int)) (photo)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH12 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n * m))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  TT && emp 
|--
  EX out : Bool,
  “ (Spec photo out) ” &&
  “ (SolverReturnBridge out 1) ”
  &&  emp
)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < (n * m))) (PreH2 : (n = ((@Zlength (List Int)) (photo)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH9 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n * m))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
|--
  “ (i < (n * m)) ” &&
  “ (n = ((@Zlength (List Int)) (photo))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m)) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66)))) ” &&
  “ (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89))) ”
  &&  (((px + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@List.flatten Int) (photo)) (0 : Int))))
  ** (charArray.missing_i px i (0 : Int) (n * m) ((@List.flatten Int) (photo)))

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67)) (PreH2 : (i < (n * m))) (PreH3 : (n = ((@Zlength (List Int)) (photo)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH10 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n * m))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
|--
  “ ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ” &&
  “ (i < (n * m)) ” &&
  “ (n = ((@Zlength (List Int)) (photo))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m)) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66)))) ” &&
  “ (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89))) ”
  &&  (((px + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@List.flatten Int) (photo)) (0 : Int))))
  ** (charArray.missing_i px i (0 : Int) (n * m) ((@List.flatten Int) (photo)))

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (photo : (List (List Int))) (px : Int) (n : Int) (m : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) (PreH2 : ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67)) (PreH3 : (i < (n * m))) (PreH4 : (n = ((@Zlength (List Int)) (photo)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66))))) (PreH11 : (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n * m))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89)))) ,
  (charArray.full px (n * m) ((@List.flatten Int) (photo)))
|--
  “ ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77) ” &&
  “ ((Znth i ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ” &&
  “ (i < (n * m)) ” &&
  “ (n = ((@Zlength (List Int)) (photo))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r photo __default))) = m)) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> forall (c : Int), ((((0 : Int) <= c) ∧ (c < m)) -> (((((((Znth c (Znth r photo __default) (0 : Int)) = 67) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 77)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 89)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 87)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 71)) ∨ ((Znth c (Znth r photo __default) (0 : Int)) = 66)))) ” &&
  “ (((@Zlength Int) (((@List.flatten Int) (photo)))) = (n * m)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n * m)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 67) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 77)) ∧ ((Znth k ((@List.flatten Int) (photo)) (0 : Int)) ≠ 89))) ”
  &&  (((px + (i * sizeof(CHAR)))) # Char |-> ((Znth i ((@List.flatten Int) (photo)) (0 : Int))))
  ** (charArray.missing_i px i (0 : Int) (n * m) ((@List.flatten Int) (photo)))


structure VC_Correct : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1
  proof_of_solver_safety_wit_2 : solver_safety_wit_2
  proof_of_solver_safety_wit_3 : solver_safety_wit_3
  proof_of_solver_safety_wit_4 : solver_safety_wit_4
  proof_of_solver_safety_wit_5 : solver_safety_wit_5
  proof_of_solver_safety_wit_6 : solver_safety_wit_6
  proof_of_solver_safety_wit_7 : solver_safety_wit_7
  proof_of_solver_safety_wit_8 : solver_safety_wit_8
  proof_of_solver_safety_wit_9 : solver_safety_wit_9
  proof_of_solver_safety_wit_10 : solver_safety_wit_10
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2
  proof_of_solver_return_wit_3 : solver_return_wit_3
  proof_of_solver_return_wit_4 : solver_return_wit_4

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P005_707A_brains_photos_goal
