import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P003_1763A_absolute_maximization_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P003_1763A_absolute_maximization_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P003_1763A_absolute_maximization_lib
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
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (3 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 512)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) < 1024)))) ,
  ((( &( "all_and" ) )) # Int |->_)
  ** ((( &( "all_or" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 512)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (3 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 512)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) < 1024)))) ,
  ((( &( "all_or" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 512)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (3 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 512)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) < 1024)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full a n input)
  ** ((( &( "all_and" ) )) # Int |-> ((Znth (0 : Int) input (0 : Int))))
  ** ((( &( "all_or" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.undef_seg a n 512)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "all_or" ) )) # Int |-> ((Z.lor all_or (Znth i input (0 : Int)))))
  ** ((( &( "all_and" ) )) # Int |-> ((Z.land all_and (Znth i input (0 : Int)))))
  ** (intArray.undef_seg a n 512)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "all_or" ) )) # Int |-> ((Z.lor all_or (Znth i input (0 : Int)))))
  ** ((( &( "all_and" ) )) # Int |-> ((Z.land all_and (Znth i input (0 : Int)))))
  ** (intArray.undef_seg a n 512)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "all_or" ) )) # Int |-> (all_or))
  ** ((( &( "all_and" ) )) # Int |-> (all_and))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 512)
|--
  “ ((all_or - all_and) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (all_or - all_and)) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (3 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 512)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) < 1024)))) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 512)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 512) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1024) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) input (0 : Int))) ” &&
  “ ((Znth (0 : Int) input (0 : Int)) < 1024) ” &&
  “ (BitwiseScanState input (0 : Int) (0 : Int) (Znth (0 : Int) input (0 : Int))) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 512)
) ∨
(
forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (3 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 512)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) < 1024)))) ,
  TT && emp 
|--
  “ (BitwiseScanState input (0 : Int) (0 : Int) (Znth (0 : Int) input (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (3 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 512)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) < 1024)))) ,
  (BitwiseScanState input (0 : Int) (0 : Int) (Znth (0 : Int) input (0 : Int)))

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 512)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 512) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024))) ” &&
  “ ((0 : Int) <= (Z.lor all_or (Znth i input (0 : Int)))) ” &&
  “ ((Z.lor all_or (Znth i input (0 : Int))) < 1024) ” &&
  “ ((0 : Int) <= (Z.land all_and (Znth i input (0 : Int)))) ” &&
  “ ((Z.land all_and (Znth i input (0 : Int))) < 1024) ” &&
  “ (BitwiseScanState input (i + 1) (Z.lor all_or (Znth i input (0 : Int))) (Z.land all_and (Znth i input (0 : Int)))) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 512)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  TT && emp 
|--
  “ (BitwiseScanState input (i + 1) (Z.lor all_or (Znth i input (0 : Int))) (Z.land all_and (Znth i input (0 : Int)))) ” &&
  “ ((Z.land all_and (Znth i input (0 : Int))) < 1024) ” &&
  “ ((0 : Int) <= (Z.land all_and (Znth i input (0 : Int)))) ” &&
  “ ((Z.lor all_or (Znth i input (0 : Int))) < 1024) ” &&
  “ ((0 : Int) <= (Z.lor all_or (Znth i input (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  (BitwiseScanState input (i + 1) (Z.lor all_or (Znth i input (0 : Int))) (Z.land all_and (Znth i input (0 : Int))))

noncomputable def solver_entail_wit_2_split_goal_2 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  ((Z.land all_and (Znth i input (0 : Int))) < 1024)

noncomputable def solver_entail_wit_2_split_goal_3 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  ((0 : Int) <= (Z.land all_and (Znth i input (0 : Int))))

noncomputable def solver_entail_wit_2_split_goal_4 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  ((Z.lor all_or (Znth i input (0 : Int))) < 1024)

noncomputable def solver_entail_wit_2_split_goal_5 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  ((0 : Int) <= (Z.lor all_or (Znth i input (0 : Int))))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 512)
|--
  “ (Spec input (all_or - all_and)) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 512)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  TT && emp 
|--
  “ (Spec input (all_or - all_and)) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  (Spec input (all_or - all_and))

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (3 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 512)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) < 1024)))) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 512)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (3 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 512) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) < 1024))) ”
  &&  (((a + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) input (0 : Int))))
  ** (intArray.missing_i a (0 : Int) (0 : Int) n input)
  ** (intArray.undef_seg a n 512)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 512)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 512) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024))) ” &&
  “ ((0 : Int) <= all_or) ” &&
  “ (all_or < 1024) ” &&
  “ ((0 : Int) <= all_and) ” &&
  “ (all_and < 1024) ” &&
  “ (BitwiseScanState input i all_or all_and) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n input)
  ** (intArray.undef_seg a n 512)

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (all_or : Int) (all_and : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 512)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024)))) (PreH8 : ((0 : Int) <= all_or)) (PreH9 : (all_or < 1024)) (PreH10 : ((0 : Int) <= all_and)) (PreH11 : (all_and < 1024)) (PreH12 : (BitwiseScanState input i all_or all_and)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 512)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 512) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) < 1024))) ” &&
  “ ((0 : Int) <= all_or) ” &&
  “ (all_or < 1024) ” &&
  “ ((0 : Int) <= all_and) ” &&
  “ (all_and < 1024) ” &&
  “ (BitwiseScanState input i all_or all_and) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n input)
  ** (intArray.undef_seg a n 512)


structure VC_Correct : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1
  proof_of_solver_safety_wit_2 : solver_safety_wit_2
  proof_of_solver_safety_wit_3 : solver_safety_wit_3
  proof_of_solver_safety_wit_4 : solver_safety_wit_4
  proof_of_solver_safety_wit_5 : solver_safety_wit_5
  proof_of_solver_safety_wit_6 : solver_safety_wit_6
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P003_1763A_absolute_maximization_goal
