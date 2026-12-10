import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.catalan_numbers.catalan_numbers_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.catalan_numbers.catalan_numbers_goal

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

noncomputable def id_safety_wit_1 : Prop :=
  forall (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 7)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= n)) (PreH5 : ((0 : Int) <= y)) (PreH6 : (y <= (n + 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (((x * (n + 1)) + y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x * (n + 1)) + y)) ”

noncomputable def id_safety_wit_2 : Prop :=
  forall (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 7)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= n)) (PreH5 : ((0 : Int) <= y)) (PreH6 : (y <= (n + 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ ((x * (n + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x * (n + 1))) ”

noncomputable def id_safety_wit_3 : Prop :=
  forall (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 7)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= n)) (PreH5 : ((0 : Int) <= y)) (PreH6 : (y <= (n + 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def id_safety_wit_4 : Prop :=
  forall (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 7)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= n)) (PreH5 : ((0 : Int) <= y)) (PreH6 : (y <= (n + 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def id_return_wit_1 : Prop :=
  forall (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 7)) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= n)) (PreH5 : ((0 : Int) <= y)) (PreH6 : (y <= (n + 1))) ,
  TT && emp 
|--
  “ (((x * (n + 1)) + y) = ((x * (n + 1)) + y)) ”
  &&  emp

noncomputable def solve_safety_wit_1 : Prop :=
  forall (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 7)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "f" ) ) 64)
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_2 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (StackTablePrefix n table (i * (n + 1)))) (PreH7 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < (i * (n + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) (i * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) (i * (n + 1)) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_3 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= (n + 1))) (PreH8 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH9 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_4 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : (i = (0 : Int))) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= (n + 1))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_5 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : (j <= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 7)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= (n + 1))) (PreH9 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH10 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_6 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (j = (0 : Int))) (PreH7 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH8 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH9 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH10 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH11 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH12 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solve_safety_wit_7 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (j = (0 : Int))) (PreH7 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH8 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH9 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH10 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH11 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH12 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solve_safety_wit_8 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (j = (0 : Int))) (PreH7 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH8 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH9 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH10 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH11 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH12 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_9 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (j = (0 : Int))) (PreH7 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH8 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH9 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH10 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH11 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH12 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_10 : Prop :=
  (
forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((i * (n + 1)) + (j - 1)))) (PreH2 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH3 : (retval = ((i * (n + 1)) + j))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH11 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH12 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH13 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH14 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH15 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH16 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH17 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (((Znth (retval_2 - (0 : Int)) table (0 : Int)) + (Znth (retval_3 - (0 : Int)) table (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (retval_2 - (0 : Int)) table (0 : Int)) + (Znth (retval_3 - (0 : Int)) table (0 : Int)))) ”
) ∨
(
forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((i * (n + 1)) + (j - 1)))) (PreH2 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH3 : (retval = ((i * (n + 1)) + j))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH11 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH12 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH13 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH14 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH15 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH16 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH17 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (((Znth (retval_2 - (0 : Int)) table (0 : Int)) + (Znth (retval_3 - (0 : Int)) table (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (retval_2 - (0 : Int)) table (0 : Int)) + (Znth (retval_3 - (0 : Int)) table (0 : Int)))) ”
)

noncomputable def solve_safety_wit_10_split_goal_1 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((i * (n + 1)) + (j - 1)))) (PreH2 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH3 : (retval = ((i * (n + 1)) + j))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH11 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH12 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH13 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH14 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH15 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH16 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH17 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (((Znth (retval_2 - (0 : Int)) table (0 : Int)) + (Znth (retval_3 - (0 : Int)) table (0 : Int))) <= INT_MAX) ”

noncomputable def solve_safety_wit_10_split_goal_2 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((i * (n + 1)) + (j - 1)))) (PreH2 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH3 : (retval = ((i * (n + 1)) + j))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH11 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH12 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH13 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH14 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH15 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH16 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH17 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((INT_MIN) <= ((Znth (retval_2 - (0 : Int)) table (0 : Int)) + (Znth (retval_3 - (0 : Int)) table (0 : Int)))) ”

noncomputable def solve_safety_wit_11 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH9 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH10 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH11 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH12 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH13 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH14 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH15 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solve_safety_wit_12 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH9 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH10 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH11 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH12 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH13 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH14 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH15 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solve_safety_wit_13 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH9 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH10 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH11 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH12 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH13 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH14 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH15 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_14 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH9 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH10 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH11 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH12 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH13 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH14 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH15 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_15 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH2 : (retval = ((i * (n + 1)) + j))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= n)) (PreH9 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH10 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH11 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH12 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH13 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH14 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH15 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH16 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def solve_safety_wit_16 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH2 : (retval = ((i * (n + 1)) + j))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= n)) (PreH9 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH10 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH11 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH12 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH13 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH14 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH15 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH16 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_17 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : (i = (0 : Int))) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= (n + 1))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (((i * (n + 1)) + j) + 1) (table ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "f" ) ) (((i * (n + 1)) + j) + 1) ((n + 1) * (n + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solve_safety_wit_18 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : (i = (0 : Int))) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= (n + 1))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (((i * (n + 1)) + j) + 1) (table ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "f" ) ) (((i * (n + 1)) + j) + 1) ((n + 1) * (n + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_19 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH2 : (retval = ((i * (n + 1)) + j))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (j = (0 : Int))) (PreH8 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH9 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH10 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH11 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH12 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH13 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (((i * (n + 1)) + j) + 1) (table ++ ((Znth (retval_2 - (0 : Int)) table (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "f" ) ) (((i * (n + 1)) + j) + 1) ((n + 1) * (n + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solve_safety_wit_20 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH2 : (retval = ((i * (n + 1)) + j))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (j = (0 : Int))) (PreH8 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH9 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH10 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH11 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH12 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH13 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (((i * (n + 1)) + j) + 1) (table ++ ((Znth (retval_2 - (0 : Int)) table (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "f" ) ) (((i * (n + 1)) + j) + 1) ((n + 1) * (n + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_21 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((i * (n + 1)) + (j - 1)))) (PreH2 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH3 : (retval = ((i * (n + 1)) + j))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH11 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH12 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH13 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH14 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH15 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH16 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH17 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (((i * (n + 1)) + j) + 1) (table ++ (((Znth (retval_2 - (0 : Int)) table (0 : Int)) + (Znth (retval_3 - (0 : Int)) table (0 : Int))) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "f" ) ) (((i * (n + 1)) + j) + 1) ((n + 1) * (n + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solve_safety_wit_22 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((i * (n + 1)) + (j - 1)))) (PreH2 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH3 : (retval = ((i * (n + 1)) + j))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH11 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH12 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH13 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH14 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH15 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH16 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH17 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (((i * (n + 1)) + j) + 1) (table ++ (((Znth (retval_2 - (0 : Int)) table (0 : Int)) + (Znth (retval_3 - (0 : Int)) table (0 : Int))) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "f" ) ) (((i * (n + 1)) + j) + 1) ((n + 1) * (n + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_23 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= (n + 1))) (PreH8 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH9 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_24 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= (n + 1))) (PreH8 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH9 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_25 : Prop :=
  forall (n : Int) (table : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 7)) (PreH3 : ((0 : Int) <= (n * (n + 1)))) (PreH4 : ((n * (n + 1)) < ((n + 1) * (n + 1)))) (PreH5 : (StackSequenceCount n (Znth (n * (n + 1)) table (0 : Int)))) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full ( &( "f" ) ) ((n + 1) * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_entail_wit_1 : Prop :=
  (
forall (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 7)) ,
  (intArray.undef_full ( &( "f" ) ) 64)
|--
  EX table : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ (StackTablePrefix n table ((0 : Int) * (n + 1))) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((0 : Int) * (n + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((0 : Int) * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((0 : Int) * (n + 1)) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
) ∨
(
forall (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 7)) ,
  (intArray.undef_full ( &( "f" ) ) 64)
|--
  EX table : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ (StackTablePrefix n table ((0 : Int) * (n + 1))) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((0 : Int) * (n + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((0 : Int) * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((0 : Int) * (n + 1)) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
)

noncomputable def solve_entail_wit_2 : Prop :=
  (
forall (n : Int) (table : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (StackTablePrefix n table (i * (n + 1)))) (PreH7 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < (i * (n + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (i * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) (i * (n + 1)) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  EX table_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ (StackTablePrefix n table_2 ((i * (n + 1)) + (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + (0 : Int)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table_2 (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table_2 (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + (0 : Int)) table_2)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + (0 : Int)) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
) ∨
(
forall (n : Int) (table : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (StackTablePrefix n table (i * (n + 1)))) (PreH7 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < (i * (n + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (i * (n + 1)) table)
|--
  EX table_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ (StackTablePrefix n table_2 ((i * (n + 1)) + (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + (0 : Int)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table_2 (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table_2 (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + (0 : Int)) table_2)
)

noncomputable def solve_entail_wit_3 : Prop :=
  (
forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= (n + 1))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  EX table_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (j = (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + j)) ” &&
  “ (((i * (n + 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j)) ” &&
  “ (StackTablePrefix n table_2 ((i * (n + 1)) + j)) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table_2 (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table_2 (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table_2)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
) ∨
(
forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= (n + 1))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  TT && emp 
|--
  “ ((((i - 1) * (n + 1)) + ((0 : Int) + 1)) < ((i * (n + 1)) + (0 : Int))) ” &&
  “ (((i * (n + 1)) + (0 : Int)) < ((n + 1) * (n + 1))) ”
  &&  emp
)

noncomputable def solve_entail_wit_3_split_goal_1 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= (n + 1))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((((i - 1) * (n + 1)) + ((0 : Int) + 1)) < ((i * (n + 1)) + (0 : Int)))

noncomputable def solve_entail_wit_3_split_goal_2 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= (n + 1))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (((i * (n + 1)) + (0 : Int)) < ((n + 1) * (n + 1)))

noncomputable def solve_entail_wit_4 : Prop :=
  (
forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= (n + 1))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  EX table_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + j)) ” &&
  “ (((i * (n + 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + (j - 1))) ” &&
  “ (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j)) ” &&
  “ (StackTablePrefix n table_2 ((i * (n + 1)) + j)) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table_2 (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table_2 (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table_2)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
) ∨
(
forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= (n + 1))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  TT && emp 
|--
  “ ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j)) ” &&
  “ (((i * (n + 1)) + j) < ((n + 1) * (n + 1))) ”
  &&  emp
)

noncomputable def solve_entail_wit_4_split_goal_1 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= (n + 1))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))

noncomputable def solve_entail_wit_4_split_goal_2 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= (n + 1))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))

noncomputable def solve_entail_wit_5_1 : Prop :=
  (
forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : (i = (0 : Int))) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= (n + 1))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (((i * (n + 1)) + j) + 1) (table ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "f" ) ) (((i * (n + 1)) + j) + 1) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  EX table_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ (StackTablePrefix n table_2 ((i * (n + 1)) + (j + 1))) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + (j + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table_2 (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table_2 (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + (j + 1)) table_2)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + (j + 1)) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
) ∨
(
forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : (i = (0 : Int))) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= (n + 1))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (((i * (n + 1)) + j) + 1) (table ++ (1 :: (@List.nil Int))))
|--
  EX table_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ (StackTablePrefix n table_2 ((i * (n + 1)) + (j + 1))) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + (j + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table_2 (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table_2 (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + (j + 1)) table_2)
)

noncomputable def solve_entail_wit_5_2 : Prop :=
  (
forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH2 : (retval = ((i * (n + 1)) + j))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (j = (0 : Int))) (PreH8 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH9 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH10 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH11 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH12 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH13 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (((i * (n + 1)) + j) + 1) (table ++ ((Znth (retval_2 - (0 : Int)) table (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "f" ) ) (((i * (n + 1)) + j) + 1) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  EX table_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ (StackTablePrefix n table_2 ((i * (n + 1)) + (j + 1))) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + (j + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table_2 (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table_2 (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + (j + 1)) table_2)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + (j + 1)) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
) ∨
(
forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH2 : (retval = ((i * (n + 1)) + j))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (j = (0 : Int))) (PreH8 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH9 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH10 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH11 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH12 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH13 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (((i * (n + 1)) + j) + 1) (table ++ ((Znth (retval_2 - (0 : Int)) table (0 : Int)) :: (@List.nil Int))))
|--
  EX table_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ (StackTablePrefix n table_2 ((i * (n + 1)) + (j + 1))) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + (j + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table_2 (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table_2 (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + (j + 1)) table_2)
)

noncomputable def solve_entail_wit_5_3 : Prop :=
  (
forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((i * (n + 1)) + (j - 1)))) (PreH2 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH3 : (retval = ((i * (n + 1)) + j))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH11 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH12 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH13 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH14 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH15 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH16 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH17 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (((i * (n + 1)) + j) + 1) (table ++ (((Znth (retval_2 - (0 : Int)) table (0 : Int)) + (Znth (retval_3 - (0 : Int)) table (0 : Int))) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "f" ) ) (((i * (n + 1)) + j) + 1) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  EX table_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ (StackTablePrefix n table_2 ((i * (n + 1)) + (j + 1))) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + (j + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table_2 (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table_2 (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + (j + 1)) table_2)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + (j + 1)) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
) ∨
(
forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((i * (n + 1)) + (j - 1)))) (PreH2 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH3 : (retval = ((i * (n + 1)) + j))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH11 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH12 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH13 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH14 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH15 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH16 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH17 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (((i * (n + 1)) + j) + 1) (table ++ (((Znth (retval_2 - (0 : Int)) table (0 : Int)) + (Znth (retval_3 - (0 : Int)) table (0 : Int))) :: (@List.nil Int))))
|--
  EX table_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ (StackTablePrefix n table_2 ((i * (n + 1)) + (j + 1))) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + (j + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table_2 (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table_2 (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + (j + 1)) table_2)
)

noncomputable def solve_entail_wit_6 : Prop :=
  (
forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= (n + 1))) (PreH8 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH9 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  EX table_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (StackTablePrefix n table_2 ((i + 1) * (n + 1))) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i + 1) * (n + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table_2 (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table_2 (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i + 1) * (n + 1)) table_2)
  ** (intArray.undef_seg ( &( "f" ) ) ((i + 1) * (n + 1)) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
) ∨
(
forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= (n + 1))) (PreH8 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH9 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
|--
  EX table_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (StackTablePrefix n table_2 ((i + 1) * (n + 1))) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i + 1) * (n + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table_2 (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table_2 (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i + 1) * (n + 1)) table_2)
  ** (intArray.undef_seg ( &( "f" ) ) ((i + 1) * (n + 1)) ((n + 1) * (n + 1)))
)

noncomputable def solve_entail_wit_7 : Prop :=
  (
forall (n : Int) (table : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (StackTablePrefix n table (i * (n + 1)))) (PreH7 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < (i * (n + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (i * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) (i * (n + 1)) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  EX table_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) < ((n + 1) * (n + 1))) ” &&
  “ (StackSequenceCount n (Znth (n * (n + 1)) table_2 (0 : Int))) ”
  &&  (intArray.full ( &( "f" ) ) ((n + 1) * (n + 1)) table_2)
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
) ∨
(
forall (n : Int) (table : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (StackTablePrefix n table (i * (n + 1)))) (PreH7 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < (i * (n + 1)))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) (i * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) (i * (n + 1)) ((n + 1) * (n + 1)))
|--
  EX table_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) < ((n + 1) * (n + 1))) ” &&
  “ (StackSequenceCount n (Znth (n * (n + 1)) table_2 (0 : Int))) ”
  &&  (intArray.full ( &( "f" ) ) ((n + 1) * (n + 1)) table_2)
)

noncomputable def solve_entail_wit_8 : Prop :=
  (
forall (n : Int) (table : (List Int)) (retval : Int) ,
forall (PreH1 : (retval = ((n * (n + 1)) + (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= (n * (n + 1)))) (PreH5 : ((n * (n + 1)) < ((n + 1) * (n + 1)))) (PreH6 : (StackSequenceCount n (Znth (n * (n + 1)) table (0 : Int)))) ,
  (intArray.full ( &( "f" ) ) ((n + 1) * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (StackSequenceCount n (Znth retval table (0 : Int))) ”
  &&  (intArray.undef_full ( &( "f" ) ) 64)
) ∨
(
forall (n : Int) (table : (List Int)) (retval : Int) ,
forall (PreH1 : (retval = ((n * (n + 1)) + (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= (n * (n + 1)))) (PreH5 : ((n * (n + 1)) < ((n + 1) * (n + 1)))) (PreH6 : (StackSequenceCount n (Znth (n * (n + 1)) table (0 : Int)))) ,
  (intArray.full ( &( "f" ) ) ((n + 1) * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (StackSequenceCount n (Znth ((n * (n + 1)) + (0 : Int)) table (0 : Int))) ”
  &&  (intArray.undef_full ( &( "f" ) ) 64)
)

noncomputable def solve_entail_wit_8_split_goal_1 : Prop :=
  forall (n : Int) (table : (List Int)) (retval : Int) ,
forall (PreH1 : (retval = ((n * (n + 1)) + (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= (n * (n + 1)))) (PreH5 : ((n * (n + 1)) < ((n + 1) * (n + 1)))) (PreH6 : (StackSequenceCount n (Znth (n * (n + 1)) table (0 : Int)))) ,
  (intArray.full ( &( "f" ) ) ((n + 1) * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (StackSequenceCount n (Znth ((n * (n + 1)) + (0 : Int)) table (0 : Int))) ”

noncomputable def solve_entail_wit_8_split_goal_spatial : Prop :=
  forall (n : Int) (table : (List Int)) (retval : Int) ,
forall (PreH1 : (retval = ((n * (n + 1)) + (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= (n * (n + 1)))) (PreH5 : ((n * (n + 1)) < ((n + 1) * (n + 1)))) (PreH6 : (StackSequenceCount n (Znth (n * (n + 1)) table (0 : Int)))) ,
  (intArray.full ( &( "f" ) ) ((n + 1) * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  (intArray.undef_full ( &( "f" ) ) 64)

noncomputable def solve_return_wit_1 : Prop :=
  forall (n : Int) (result : Int) ,
forall (PreH1 : (StackSequenceCount n result)) ,
  TT && emp 
|--
  “ (StackSequenceCount n result) ”
  &&  emp

noncomputable def solve_partial_solve_wit_1 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (j <= n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 7)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= (n + 1))) (PreH9 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH10 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (i = (0 : Int)) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (StackTablePrefix n table ((i * (n + 1)) + j)) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)

noncomputable def solve_partial_solve_wit_2 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : (i = (0 : Int))) (PreH3 : (j <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= (n + 1))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (retval = ((i * (n + 1)) + j)) ” &&
  “ (i = (0 : Int)) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (StackTablePrefix n table ((i * (n + 1)) + j)) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (((( &( "f" ) ) + (retval * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i ( &( "f" ) ) retval ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)

noncomputable def solve_partial_solve_wit_3 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 7)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (j = (0 : Int))) (PreH6 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH7 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH8 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH9 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH10 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH11 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (j = (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + j)) ” &&
  “ (((i * (n + 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j)) ” &&
  “ (StackTablePrefix n table ((i * (n + 1)) + j)) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)

noncomputable def solve_partial_solve_wit_4 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (j = (0 : Int))) (PreH7 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH8 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH9 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH10 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH11 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH12 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ (retval = ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (j = (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + j)) ” &&
  “ (((i * (n + 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j)) ” &&
  “ (StackTablePrefix n table ((i * (n + 1)) + j)) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)

noncomputable def solve_partial_solve_wit_5 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH2 : (retval = ((i * (n + 1)) + j))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (j = (0 : Int))) (PreH8 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH9 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH10 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH11 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH12 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH13 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (retval_2 = (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ (retval = ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (j = (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + j)) ” &&
  “ (((i * (n + 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j)) ” &&
  “ (StackTablePrefix n table ((i * (n + 1)) + j)) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (((( &( "f" ) ) + (retval_2 * sizeof(INT)))) # Int |-> ((Znth (retval_2 - (0 : Int)) table (0 : Int))))
  ** (intArray.missing_i ( &( "f" ) ) retval_2 (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)

noncomputable def solve_partial_solve_wit_6 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH2 : (retval = ((i * (n + 1)) + j))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (j = (0 : Int))) (PreH8 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH9 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH10 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH11 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH12 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH13 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (retval_2 = (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ (retval = ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (j = (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + j)) ” &&
  “ (((i * (n + 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j)) ” &&
  “ (StackTablePrefix n table ((i * (n + 1)) + j)) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (((( &( "f" ) ) + (retval * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i ( &( "f" ) ) retval ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)

noncomputable def solve_partial_solve_wit_7 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 7)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH8 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH9 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH10 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH11 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH12 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH13 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH14 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + j)) ” &&
  “ (((i * (n + 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + (j - 1))) ” &&
  “ (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j)) ” &&
  “ (StackTablePrefix n table ((i * (n + 1)) + j)) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)

noncomputable def solve_partial_solve_wit_8 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval = ((i * (n + 1)) + j))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH9 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH10 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH11 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH12 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH13 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH14 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH15 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ (retval = ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + j)) ” &&
  “ (((i * (n + 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + (j - 1))) ” &&
  “ (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j)) ” &&
  “ (StackTablePrefix n table ((i * (n + 1)) + j)) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)

noncomputable def solve_partial_solve_wit_9 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH2 : (retval = ((i * (n + 1)) + j))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= n)) (PreH9 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH10 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH11 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH12 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH13 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH14 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH15 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH16 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (retval_2 = (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ (retval = ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + j)) ” &&
  “ (((i * (n + 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + (j - 1))) ” &&
  “ (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j)) ” &&
  “ (StackTablePrefix n table ((i * (n + 1)) + j)) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (((( &( "f" ) ) + (retval_2 * sizeof(INT)))) # Int |-> ((Znth (retval_2 - (0 : Int)) table (0 : Int))))
  ** (intArray.missing_i ( &( "f" ) ) retval_2 (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)

noncomputable def solve_partial_solve_wit_10 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH2 : (retval = ((i * (n + 1)) + j))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= n)) (PreH9 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH10 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH11 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH12 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH13 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH14 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH15 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH16 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j - 1)) ” &&
  “ ((j - 1) <= (n + 1)) ” &&
  “ (retval_2 = (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ (retval = ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + j)) ” &&
  “ (((i * (n + 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + (j - 1))) ” &&
  “ (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j)) ” &&
  “ (StackTablePrefix n table ((i * (n + 1)) + j)) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)

noncomputable def solve_partial_solve_wit_11 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((i * (n + 1)) + (j - 1)))) (PreH2 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH3 : (retval = ((i * (n + 1)) + j))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH11 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH12 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH13 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH14 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH15 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH16 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH17 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (retval_3 = ((i * (n + 1)) + (j - 1))) ” &&
  “ (retval_2 = (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ (retval = ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + j)) ” &&
  “ (((i * (n + 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + (j - 1))) ” &&
  “ (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j)) ” &&
  “ (StackTablePrefix n table ((i * (n + 1)) + j)) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (((( &( "f" ) ) + (retval_3 * sizeof(INT)))) # Int |-> ((Znth (retval_3 - (0 : Int)) table (0 : Int))))
  ** (intArray.missing_i ( &( "f" ) ) retval_3 (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)

noncomputable def solve_partial_solve_wit_12 : Prop :=
  forall (n : Int) (table : (List Int)) (i : Int) (j : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (retval_3 = ((i * (n + 1)) + (j - 1)))) (PreH2 : (retval_2 = (((i - 1) * (n + 1)) + (j + 1)))) (PreH3 : (retval = ((i * (n + 1)) + j))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : ((0 : Int) <= ((i * (n + 1)) + j))) (PreH11 : (((i * (n + 1)) + j) < ((n + 1) * (n + 1)))) (PreH12 : ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1)))) (PreH13 : ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j))) (PreH14 : ((0 : Int) <= ((i * (n + 1)) + (j - 1)))) (PreH15 : (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j))) (PreH16 : (StackTablePrefix n table ((i * (n + 1)) + j))) (PreH17 : forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c))))))) ,
  (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (retval_3 = ((i * (n + 1)) + (j - 1))) ” &&
  “ (retval_2 = (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ (retval = ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + j)) ” &&
  “ (((i * (n + 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= (((i - 1) * (n + 1)) + (j + 1))) ” &&
  “ ((((i - 1) * (n + 1)) + (j + 1)) < ((i * (n + 1)) + j)) ” &&
  “ ((0 : Int) <= ((i * (n + 1)) + (j - 1))) ” &&
  “ (((i * (n + 1)) + (j - 1)) < ((i * (n + 1)) + j)) ” &&
  “ (StackTablePrefix n table ((i * (n + 1)) + j)) ” &&
  “ forall (r : Int), forall (c : Int), (((((((0 : Int) <= r) ∧ (r <= n)) ∧ ((0 : Int) <= c)) ∧ (c <= n)) ∧ (((r * (n + 1)) + c) < ((i * (n + 1)) + j))) -> (((0 : Int) <= (Znth ((r * (n + 1)) + c) table (0 : Int))) ∧ ((Znth ((r * (n + 1)) + c) table (0 : Int)) <= (Zpower (2) (((2 * r) + c)))))) ”
  &&  (((( &( "f" ) ) + (retval * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i ( &( "f" ) ) retval ((i * (n + 1)) + j) ((n + 1) * (n + 1)))
  ** (intArray.seg ( &( "f" ) ) (0 : Int) ((i * (n + 1)) + j) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)

noncomputable def solve_partial_solve_wit_13 : Prop :=
  forall (n : Int) (table : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 7)) (PreH3 : ((0 : Int) <= (n * (n + 1)))) (PreH4 : ((n * (n + 1)) < ((n + 1) * (n + 1)))) (PreH5 : (StackSequenceCount n (Znth (n * (n + 1)) table (0 : Int)))) ,
  (intArray.full ( &( "f" ) ) ((n + 1) * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) < ((n + 1) * (n + 1))) ” &&
  “ (StackSequenceCount n (Znth (n * (n + 1)) table (0 : Int))) ”
  &&  (intArray.full ( &( "f" ) ) ((n + 1) * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)

noncomputable def solve_partial_solve_wit_14 : Prop :=
  forall (n : Int) (table : (List Int)) (retval : Int) ,
forall (PreH1 : (retval = ((n * (n + 1)) + (0 : Int)))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 7)) (PreH4 : ((0 : Int) <= (n * (n + 1)))) (PreH5 : ((n * (n + 1)) < ((n + 1) * (n + 1)))) (PreH6 : (StackSequenceCount n (Znth (n * (n + 1)) table (0 : Int)))) ,
  (intArray.full ( &( "f" ) ) ((n + 1) * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)
|--
  “ (retval = ((n * (n + 1)) + (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 7) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) < ((n + 1) * (n + 1))) ” &&
  “ (StackSequenceCount n (Znth (n * (n + 1)) table (0 : Int))) ”
  &&  (((( &( "f" ) ) + (retval * sizeof(INT)))) # Int |-> ((Znth retval table (0 : Int))))
  ** (intArray.missing_i ( &( "f" ) ) retval (0 : Int) ((n + 1) * (n + 1)) table)
  ** (intArray.undef_seg ( &( "f" ) ) ((n + 1) * (n + 1)) 64)


structure VC_Correct : Type where
  proof_of_id_safety_wit_1 : id_safety_wit_1
  proof_of_id_safety_wit_2 : id_safety_wit_2
  proof_of_id_safety_wit_3 : id_safety_wit_3
  proof_of_id_safety_wit_4 : id_safety_wit_4
  proof_of_id_return_wit_1 : id_return_wit_1
  proof_of_solve_safety_wit_1 : solve_safety_wit_1
  proof_of_solve_safety_wit_2 : solve_safety_wit_2
  proof_of_solve_safety_wit_3 : solve_safety_wit_3
  proof_of_solve_safety_wit_4 : solve_safety_wit_4
  proof_of_solve_safety_wit_5 : solve_safety_wit_5
  proof_of_solve_safety_wit_6 : solve_safety_wit_6
  proof_of_solve_safety_wit_7 : solve_safety_wit_7
  proof_of_solve_safety_wit_8 : solve_safety_wit_8
  proof_of_solve_safety_wit_9 : solve_safety_wit_9
  proof_of_solve_safety_wit_11 : solve_safety_wit_11
  proof_of_solve_safety_wit_12 : solve_safety_wit_12
  proof_of_solve_safety_wit_13 : solve_safety_wit_13
  proof_of_solve_safety_wit_14 : solve_safety_wit_14
  proof_of_solve_safety_wit_15 : solve_safety_wit_15
  proof_of_solve_safety_wit_16 : solve_safety_wit_16
  proof_of_solve_safety_wit_17 : solve_safety_wit_17
  proof_of_solve_safety_wit_18 : solve_safety_wit_18
  proof_of_solve_safety_wit_19 : solve_safety_wit_19
  proof_of_solve_safety_wit_20 : solve_safety_wit_20
  proof_of_solve_safety_wit_21 : solve_safety_wit_21
  proof_of_solve_safety_wit_22 : solve_safety_wit_22
  proof_of_solve_safety_wit_23 : solve_safety_wit_23
  proof_of_solve_safety_wit_24 : solve_safety_wit_24
  proof_of_solve_safety_wit_25 : solve_safety_wit_25
  proof_of_solve_return_wit_1 : solve_return_wit_1
  proof_of_solve_partial_solve_wit_1 : solve_partial_solve_wit_1
  proof_of_solve_partial_solve_wit_2 : solve_partial_solve_wit_2
  proof_of_solve_partial_solve_wit_3 : solve_partial_solve_wit_3
  proof_of_solve_partial_solve_wit_4 : solve_partial_solve_wit_4
  proof_of_solve_partial_solve_wit_5 : solve_partial_solve_wit_5
  proof_of_solve_partial_solve_wit_6 : solve_partial_solve_wit_6
  proof_of_solve_partial_solve_wit_7 : solve_partial_solve_wit_7
  proof_of_solve_partial_solve_wit_8 : solve_partial_solve_wit_8
  proof_of_solve_partial_solve_wit_9 : solve_partial_solve_wit_9
  proof_of_solve_partial_solve_wit_10 : solve_partial_solve_wit_10
  proof_of_solve_partial_solve_wit_11 : solve_partial_solve_wit_11
  proof_of_solve_partial_solve_wit_12 : solve_partial_solve_wit_12
  proof_of_solve_partial_solve_wit_13 : solve_partial_solve_wit_13
  proof_of_solve_partial_solve_wit_14 : solve_partial_solve_wit_14
  proof_of_solve_safety_wit_10 : solve_safety_wit_10
  proof_of_solve_entail_wit_1 : solve_entail_wit_1
  proof_of_solve_entail_wit_2 : solve_entail_wit_2
  proof_of_solve_entail_wit_3 : solve_entail_wit_3
  proof_of_solve_entail_wit_4 : solve_entail_wit_4
  proof_of_solve_entail_wit_5_1 : solve_entail_wit_5_1
  proof_of_solve_entail_wit_5_2 : solve_entail_wit_5_2
  proof_of_solve_entail_wit_5_3 : solve_entail_wit_5_3
  proof_of_solve_entail_wit_6 : solve_entail_wit_6
  proof_of_solve_entail_wit_7 : solve_entail_wit_7
  proof_of_solve_entail_wit_8 : solve_entail_wit_8

end SimpleC.EE.LLM_bench.Algorithms.catalan_numbers.catalan_numbers_goal
