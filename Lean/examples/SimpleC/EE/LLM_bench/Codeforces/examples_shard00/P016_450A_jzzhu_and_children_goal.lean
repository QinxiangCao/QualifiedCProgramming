import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_lib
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
  forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (wants_data)))) (PreH2 : (((@Zlength Int) (wants_data)) <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth i wants_data (0 : Int))) ∧ ((Znth i wants_data (0 : Int)) <= 100)))) (PreH6 : (n = ((@Zlength Int) (wants_data)))) ,
  ((( &( "best" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int |-> (1))
  ** ((( &( "wants" ) )) # Ptr |-> (wants))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full wants n wants_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (wants_data)))) (PreH2 : (((@Zlength Int) (wants_data)) <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth i wants_data (0 : Int))) ∧ ((Znth i wants_data (0 : Int)) <= 100)))) (PreH6 : (n = ((@Zlength Int) (wants_data)))) ,
  ((( &( "answer" ) )) # Int |->_)
  ** ((( &( "wants" ) )) # Ptr |-> (wants))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full wants n wants_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (wants_data)))) (PreH2 : (((@Zlength Int) (wants_data)) <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth i wants_data (0 : Int))) ∧ ((Znth i wants_data (0 : Int)) <= 100)))) (PreH6 : (n = ((@Zlength Int) (wants_data)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "answer" ) )) # Int |-> (1))
  ** ((( &( "wants" ) )) # Ptr |-> (wants))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full wants n wants_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Int) (wants_data)))) (PreH3 : (((@Zlength Int) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH7 : (n = ((@Zlength Int) (wants_data)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer)) ,
  (intArray.full wants n wants_data)
  ** ((( &( "turns" ) )) # Int |->_)
  ** ((( &( "wants" ) )) # Ptr |-> (wants))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((((Znth i wants_data (0 : Int)) + m) - 1) ≠ (INT_MIN)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Int) (wants_data)))) (PreH3 : (((@Zlength Int) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH7 : (n = ((@Zlength Int) (wants_data)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer)) ,
  (intArray.full wants n wants_data)
  ** ((( &( "turns" ) )) # Int |->_)
  ** ((( &( "wants" ) )) # Ptr |-> (wants))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((((Znth i wants_data (0 : Int)) + m) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth i wants_data (0 : Int)) + m) - 1)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Int) (wants_data)))) (PreH3 : (((@Zlength Int) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH7 : (n = ((@Zlength Int) (wants_data)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer)) ,
  (intArray.full wants n wants_data)
  ** ((( &( "turns" ) )) # Int |->_)
  ** ((( &( "wants" ) )) # Ptr |-> (wants))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (((Znth i wants_data (0 : Int)) + m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i wants_data (0 : Int)) + m)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Int) (wants_data)))) (PreH3 : (((@Zlength Int) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH7 : (n = ((@Zlength Int) (wants_data)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer)) ,
  (intArray.full wants n wants_data)
  ** ((( &( "turns" ) )) # Int |->_)
  ** ((( &( "wants" ) )) # Ptr |-> (wants))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) >= best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (wants_data)))) (PreH4 : (((@Zlength Int) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH8 : (n = ((@Zlength Int) (wants_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer)) ,
  (intArray.full wants n wants_data)
  ** ((( &( "turns" ) )) # Int |-> ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m)))
  ** ((( &( "wants" ) )) # Ptr |-> (wants))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "best" ) )) # Int |-> ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) >= best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (wants_data)))) (PreH4 : (((@Zlength Int) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH8 : (n = ((@Zlength Int) (wants_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer)) ,
  (intArray.full wants n wants_data)
  ** ((( &( "turns" ) )) # Int |-> ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m)))
  ** ((( &( "wants" ) )) # Ptr |-> (wants))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "best" ) )) # Int |-> ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) >= best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (wants_data)))) (PreH4 : (((@Zlength Int) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH8 : (n = ((@Zlength Int) (wants_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer)) ,
  (intArray.full wants n wants_data)
  ** ((( &( "wants" ) )) # Ptr |-> (wants))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((i + 1)))
  ** ((( &( "best" ) )) # Int |-> ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) >= best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (wants_data)))) (PreH4 : (((@Zlength Int) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH8 : (n = ((@Zlength Int) (wants_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer)) ,
  (intArray.full wants n wants_data)
  ** ((( &( "wants" ) )) # Ptr |-> (wants))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((i + 1)))
  ** ((( &( "best" ) )) # Int |-> ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) < best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (wants_data)))) (PreH4 : (((@Zlength Int) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH8 : (n = ((@Zlength Int) (wants_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer)) ,
  (intArray.full wants n wants_data)
  ** ((( &( "wants" ) )) # Ptr |-> (wants))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) < best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (wants_data)))) (PreH4 : (((@Zlength Int) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH8 : (n = ((@Zlength Int) (wants_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer)) ,
  (intArray.full wants n wants_data)
  ** ((( &( "wants" ) )) # Ptr |-> (wants))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (wants_data)))) (PreH2 : (((@Zlength Int) (wants_data)) <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth i wants_data (0 : Int))) ∧ ((Znth i wants_data (0 : Int)) <= 100)))) (PreH6 : (n = ((@Zlength Int) (wants_data)))) ,
  (intArray.full wants n wants_data)
|--
  “ (1 <= ((@Zlength Int) (wants_data))) ” &&
  “ (((@Zlength Int) (wants_data)) <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100))) ” &&
  “ (n = ((@Zlength Int) (wants_data))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (LastMaxPrefix m wants_data (0 : Int) (0 : Int) 1) ”
  &&  (intArray.full wants n wants_data)
) ∨
(
forall (wants_data : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (wants_data)))) (PreH2 : (((@Zlength Int) (wants_data)) <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth i wants_data (0 : Int))) ∧ ((Znth i wants_data (0 : Int)) <= 100)))) (PreH6 : (n = ((@Zlength Int) (wants_data)))) ,
  TT && emp 
|--
  “ (LastMaxPrefix m wants_data (0 : Int) (0 : Int) 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (wants_data : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (wants_data)))) (PreH2 : (((@Zlength Int) (wants_data)) <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth i wants_data (0 : Int))) ∧ ((Znth i wants_data (0 : Int)) <= 100)))) (PreH6 : (n = ((@Zlength Int) (wants_data)))) ,
  (LastMaxPrefix m wants_data (0 : Int) (0 : Int) 1)

noncomputable def solver_entail_wit_2_1 : Prop :=
  (
forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) >= best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (wants_data)))) (PreH4 : (((@Zlength Int) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH8 : (n = ((@Zlength Int) (wants_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer)) ,
  (intArray.full wants n wants_data)
|--
  “ (1 <= ((@Zlength Int) (wants_data))) ” &&
  “ (((@Zlength Int) (wants_data)) <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100))) ” &&
  “ (n = ((@Zlength Int) (wants_data))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (LastMaxPrefix m wants_data (i + 1) (Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) (i + 1)) ”
  &&  (intArray.full wants n wants_data)
) ∨
(
forall (wants_data : (List Int)) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) >= best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (wants_data)))) (PreH4 : (((@Zlength Int) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH8 : (n = ((@Zlength Int) (wants_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer)) ,
  TT && emp 
|--
  “ (LastMaxPrefix m wants_data (i + 1) (Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 : Prop :=
  forall (wants_data : (List Int)) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) >= best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (wants_data)))) (PreH4 : (((@Zlength Int) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH8 : (n = ((@Zlength Int) (wants_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer)) ,
  (LastMaxPrefix m wants_data (i + 1) (Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) (i + 1))

noncomputable def solver_entail_wit_2_2 : Prop :=
  (
forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) < best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (wants_data)))) (PreH4 : (((@Zlength Int) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH8 : (n = ((@Zlength Int) (wants_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer)) ,
  (intArray.full wants n wants_data)
|--
  “ (1 <= ((@Zlength Int) (wants_data))) ” &&
  “ (((@Zlength Int) (wants_data)) <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100))) ” &&
  “ (n = ((@Zlength Int) (wants_data))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (LastMaxPrefix m wants_data (i + 1) best answer) ”
  &&  (intArray.full wants n wants_data)
) ∨
(
forall (wants_data : (List Int)) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) < best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (wants_data)))) (PreH4 : (((@Zlength Int) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH8 : (n = ((@Zlength Int) (wants_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer)) ,
  TT && emp 
|--
  “ (LastMaxPrefix m wants_data (i + 1) best answer) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 : Prop :=
  forall (wants_data : (List Int)) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : ((Z.quot (((Znth i wants_data (0 : Int)) + m) - 1) m) < best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Int) (wants_data)))) (PreH4 : (((@Zlength Int) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH8 : (n = ((@Zlength Int) (wants_data)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer)) ,
  (LastMaxPrefix m wants_data (i + 1) best answer)

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Int) (wants_data)))) (PreH3 : (((@Zlength Int) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH7 : (n = ((@Zlength Int) (wants_data)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer)) ,
  (intArray.full wants n wants_data)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_lib.Spec  m wants_data answer) ”
  &&  (intArray.full wants n wants_data)
) ∨
(
forall (wants_data : (List Int)) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Int) (wants_data)))) (PreH3 : (((@Zlength Int) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH7 : (n = ((@Zlength Int) (wants_data)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_lib.Spec  m wants_data answer) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (wants_data : (List Int)) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Int) (wants_data)))) (PreH3 : (((@Zlength Int) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH7 : (n = ((@Zlength Int) (wants_data)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_lib.Spec  m wants_data answer)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (wants_data : (List Int)) (wants : Int) (n : Int) (m : Int) (i : Int) (answer : Int) (best : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Int) (wants_data)))) (PreH3 : (((@Zlength Int) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100)))) (PreH7 : (n = ((@Zlength Int) (wants_data)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer)) ,
  (intArray.full wants n wants_data)
|--
  “ (i < n) ” &&
  “ (1 <= ((@Zlength Int) (wants_data))) ” &&
  “ (((@Zlength Int) (wants_data)) <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (wants_data)))) -> ((1 <= (Znth j wants_data (0 : Int))) ∧ ((Znth j wants_data (0 : Int)) <= 100))) ” &&
  “ (n = ((@Zlength Int) (wants_data))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (LastMaxPrefix m wants_data i best answer) ”
  &&  (((wants + (i * sizeof(INT)))) # Int |-> ((Znth i wants_data (0 : Int))))
  ** (intArray.missing_i wants i (0 : Int) n wants_data)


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
  proof_of_solver_safety_wit_11 : solver_safety_wit_11
  proof_of_solver_safety_wit_12 : solver_safety_wit_12
  proof_of_solver_safety_wit_13 : solver_safety_wit_13
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_goal
