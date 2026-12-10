import SimpleC.SL.LeanPrinterPrelude


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.sum_goal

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

noncomputable def arr_sum_safety_wit_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_safety_wit_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "ret" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_safety_wit_3 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
)

noncomputable def arr_sum_safety_wit_3_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ”

noncomputable def arr_sum_safety_wit_3_split_goal_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”

noncomputable def arr_sum_safety_wit_4 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def arr_sum_safety_wit_5 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_entail_wit_1 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_entail_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))))

noncomputable def arr_sum_entail_wit_2 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_entail_wit_2_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l)))))

noncomputable def arr_sum_return_wit_1 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ (ret = (sum (l))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
)

noncomputable def arr_sum_return_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (ret = (sum (l)))

noncomputable def arr_sum_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ (i < n) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)

noncomputable def arr_sum_do_while_safety_wit_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_do_while_safety_wit_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "ret" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_do_while_safety_wit_3 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "ret" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ (((0 : Int) + (Znth (0 : Int) l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + (Znth (0 : Int) l (0 : Int)))) ”

noncomputable def arr_sum_do_while_safety_wit_4 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "ret" ) )) # Int |-> (((0 : Int) + (Znth (0 : Int) l (0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ (((0 : Int) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + 1)) ”

noncomputable def arr_sum_do_while_safety_wit_5 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "ret" ) )) # Int |-> (((0 : Int) + (Znth (0 : Int) l (0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_do_while_safety_wit_6 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def arr_sum_do_while_safety_wit_7 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_do_while_safety_wit_8 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
)

noncomputable def arr_sum_do_while_safety_wit_8_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ”

noncomputable def arr_sum_do_while_safety_wit_8_split_goal_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”

noncomputable def arr_sum_do_while_entail_wit_1 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_do_while_entail_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l)))))

noncomputable def arr_sum_do_while_entail_wit_2 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ” &&
  “ (((0 : Int) + (Znth (0 : Int) l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (l))))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ (((0 : Int) + (Znth (0 : Int) l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_do_while_entail_wit_2_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (((0 : Int) + (Znth (0 : Int) l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (l)))))

noncomputable def arr_sum_do_while_return_wit_1 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i = n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ (ret = (sum (l))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i = n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
)

noncomputable def arr_sum_do_while_return_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i = n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (ret = (sum (l)))

noncomputable def arr_sum_do_while_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ”
  &&  (((a + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** (intArray.missing_i a (0 : Int) (0 : Int) n l)

noncomputable def arr_sum_do_while_partial_solve_wit_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ (i ≠ n) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)

noncomputable def arr_sum_for_safety_wit_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "ret" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_for_safety_wit_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "ret" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_for_safety_wit_3 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
)

noncomputable def arr_sum_for_safety_wit_3_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ”

noncomputable def arr_sum_for_safety_wit_3_split_goal_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”

noncomputable def arr_sum_for_safety_wit_4 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def arr_sum_for_safety_wit_5 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_for_entail_wit_1 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_for_entail_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))))

noncomputable def arr_sum_for_entail_wit_2 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_for_entail_wit_2_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l)))))

noncomputable def arr_sum_for_return_wit_1 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ (ret = (sum (l))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
)

noncomputable def arr_sum_for_return_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (ret = (sum (l)))

noncomputable def arr_sum_for_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ (i < n) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)

noncomputable def arr_sum_which_implies_safety_wit_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "ret" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_which_implies_safety_wit_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "ret" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_which_implies_safety_wit_3 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
)

noncomputable def arr_sum_which_implies_safety_wit_3_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ”

noncomputable def arr_sum_which_implies_safety_wit_3_split_goal_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”

noncomputable def arr_sum_which_implies_safety_wit_4 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def arr_sum_which_implies_safety_wit_5 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_which_implies_entail_wit_1 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_which_implies_entail_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))))

noncomputable def arr_sum_which_implies_entail_wit_2 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_which_implies_entail_wit_2_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l)))))

noncomputable def arr_sum_which_implies_return_wit_1 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ (ret = (sum (l))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
)

noncomputable def arr_sum_which_implies_return_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (ret = (sum (l)))

noncomputable def arr_sum_which_implies_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ (i < n) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)

noncomputable def arr_sum_update_safety_wit_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "ret" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_update_safety_wit_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "ret" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_update_safety_wit_3 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l1 (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l1 (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l1 (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l1 (0 : Int)))) ”
)

noncomputable def arr_sum_update_safety_wit_3_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l1 (0 : Int))) <= INT_MAX) ”

noncomputable def arr_sum_update_safety_wit_3_split_goal_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((INT_MIN) <= (ret + (Znth i l1 (0 : Int)))) ”

noncomputable def arr_sum_update_safety_wit_4 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l1 (0 : Int)))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_update_safety_wit_5 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((0 : Int)) (l1)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l1 (0 : Int)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def arr_sum_update_safety_wit_6 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((0 : Int)) (l1)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l1 (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_update_entail_wit_1 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  EX l1 : (List Int),
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ (n = ((@Zlength Int) (l1))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k l1 (0 : Int)) = (0 : Int))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int)))) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ”
  &&  (intArray.full a n l1)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k l (0 : Int)) = (Znth k l (0 : Int)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k l (0 : Int)) = (0 : Int))) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ (n = ((@Zlength Int) (l))) ”
  &&  emp
)

noncomputable def arr_sum_update_entail_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))))

noncomputable def arr_sum_update_entail_wit_1_split_goal_2 : Prop :=
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k l (0 : Int)) = (Znth k l (0 : Int))))

noncomputable def arr_sum_update_entail_wit_1_split_goal_3 : Prop :=
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k l (0 : Int)) = (0 : Int)))

noncomputable def arr_sum_update_entail_wit_1_split_goal_4 : Prop :=
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (n = ((@Zlength Int) (l)))

noncomputable def arr_sum_update_entail_wit_1_split_goal_5 : Prop :=
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (n = ((@Zlength Int) (l)))

noncomputable def arr_sum_update_entail_wit_2 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((0 : Int)) (l1)))
|--
  EX l1_2 : (List Int),
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ (n = ((@Zlength Int) (l1_2))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k l1_2 (0 : Int)) = (0 : Int))) ” &&
  “ forall (k : Int), ((((i + 1) <= k) ∧ (k < n)) -> ((Znth k l1_2 (0 : Int)) = (Znth k l (0 : Int)))) ” &&
  “ ((ret + (Znth i l1 (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  (intArray.full a n l1_2)
) ∨
(
forall (l : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ ((ret + (Znth i l1 (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ” &&
  “ forall (k : Int), ((((i + 1) <= k) ∧ (k < n)) -> ((Znth k ((@replace_Znth Int) (i) ((0 : Int)) (l1)) (0 : Int)) = (Znth k l (0 : Int)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k ((@replace_Znth Int) (i) ((0 : Int)) (l1)) (0 : Int)) = (0 : Int))) ” &&
  “ (n = ((@Zlength Int) (((@replace_Znth Int) (i) ((0 : Int)) (l1))))) ”
  &&  emp
)

noncomputable def arr_sum_update_entail_wit_2_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  ((ret + (Znth i l1 (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l)))))

noncomputable def arr_sum_update_entail_wit_2_split_goal_2 : Prop :=
  forall (l : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  forall (k : Int), ((((i + 1) <= k) ∧ (k < n)) -> ((Znth k ((@replace_Znth Int) (i) ((0 : Int)) (l1)) (0 : Int)) = (Znth k l (0 : Int))))

noncomputable def arr_sum_update_entail_wit_2_split_goal_3 : Prop :=
  forall (l : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k ((@replace_Znth Int) (i) ((0 : Int)) (l1)) (0 : Int)) = (0 : Int)))

noncomputable def arr_sum_update_entail_wit_2_split_goal_4 : Prop :=
  forall (l : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (n = ((@Zlength Int) (((@replace_Znth Int) (i) ((0 : Int)) (l1)))))

noncomputable def arr_sum_update_return_wit_1 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l1)
|--
  EX l1_2 : (List Int),
  “ (ret = (sum (l))) ” &&
  “ (n = ((@Zlength Int) (l1_2))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l1_2 (0 : Int)) = (0 : Int))) ”
  &&  (intArray.full a n l1_2)
) ∨
(
forall (l : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l1 (0 : Int)) = (0 : Int))) ” &&
  “ (ret = (sum (l))) ”
  &&  emp
)

noncomputable def arr_sum_update_return_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l1 (0 : Int)) = (0 : Int)))

noncomputable def arr_sum_update_return_wit_1_split_goal_2 : Prop :=
  forall (l : (List Int)) (n : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (ret = (sum (l)))

noncomputable def arr_sum_update_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l1)
|--
  “ (i < n) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ (n = ((@Zlength Int) (l1))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int))) ” &&
  “ forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int)))) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l1 (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l1)

noncomputable def arr_sum_update_partial_solve_wit_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (l1 : (List Int)) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (n = ((@Zlength Int) (l1)))) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int)))) (PreH10 : forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int))))) (PreH11 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l1)
|--
  “ (i < n) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ (n = ((@Zlength Int) (l1))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l1 (0 : Int)) = (0 : Int))) ” &&
  “ forall (k : Int), (((i <= k) ∧ (k < n)) -> ((Znth k l1 (0 : Int)) = (Znth k l (0 : Int)))) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a i (0 : Int) n l1)

noncomputable def arr_sum_pointer_safety_wit_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_pointer_safety_wit_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "ret" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_pointer_safety_wit_3 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH6 : (n = ((@Zlength Int) (l)))) (PreH7 : (endp = (a + (n * sizeof(INT))))) (PreH8 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "endp" ) )) # Ptr |-> (endp))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_pointer_safety_wit_4 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : (endp ≠ (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "endp" ) )) # Ptr |-> (endp))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : (endp ≠ (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "endp" ) )) # Ptr |-> (endp))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
)

noncomputable def arr_sum_pointer_safety_wit_4_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : (endp ≠ (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "endp" ) )) # Ptr |-> (endp))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ”

noncomputable def arr_sum_pointer_safety_wit_4_split_goal_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : (endp ≠ (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "endp" ) )) # Ptr |-> (endp))
  ** ((( &( "ret" ) )) # Int |-> (ret))
|--
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”

noncomputable def arr_sum_pointer_safety_wit_5 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : (endp ≠ (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "endp" ) )) # Ptr |-> (endp))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def arr_sum_pointer_safety_wit_6 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : (endp ≠ (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "endp" ) )) # Ptr |-> (endp))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_pointer_entail_wit_1 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ ((a + (n * sizeof(INT))) = (a + (n * sizeof(INT)))) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ” &&
  “ (n = ((@Zlength Int) (l))) ”
  &&  emp
)

noncomputable def arr_sum_pointer_entail_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))))

noncomputable def arr_sum_pointer_entail_wit_1_split_goal_2 : Prop :=
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (n = ((@Zlength Int) (l)))

noncomputable def arr_sum_pointer_entail_wit_2 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((Z.quot (endp - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (endp ≠ (a + (i * sizeof(INT)))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ (endp = (a + (n * sizeof(INT)))) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((Z.quot (endp - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ (endp ≠ (a + (i * sizeof(INT)))) ” &&
  “ (i < n) ”
  &&  emp
)

noncomputable def arr_sum_pointer_entail_wit_2_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((Z.quot (endp - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (endp ≠ (a + (i * sizeof(INT))))

noncomputable def arr_sum_pointer_entail_wit_2_split_goal_2 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((Z.quot (endp - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (i < n)

noncomputable def arr_sum_pointer_entail_wit_3 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : (endp ≠ (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ (endp = (a + (n * sizeof(INT)))) ” &&
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : (endp ≠ (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_pointer_entail_wit_3_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : (endp ≠ (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l)))))

noncomputable def arr_sum_pointer_return_wit_1 : Prop :=
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((Z.quot (endp - (a + (i * sizeof(INT)))) sizeof(INT)) = (0 : Int))) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ (ret = (sum (l))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((Z.quot (endp - (a + (i * sizeof(INT)))) sizeof(INT)) = (0 : Int))) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
)

noncomputable def arr_sum_pointer_return_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((Z.quot (endp - (a + (i * sizeof(INT)))) sizeof(INT)) = (0 : Int))) (PreH2 : ((0 : Int) < n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (ret = (sum (l)))

noncomputable def arr_sum_pointer_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (endp : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) (PreH5 : (endp ≠ (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (n = ((@Zlength Int) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (endp ≠ (a + (i * sizeof(INT)))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ (endp = (a + (n * sizeof(INT)))) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)


structure VC_Correct : Type where
  proof_of_arr_sum_safety_wit_1 : arr_sum_safety_wit_1
  proof_of_arr_sum_safety_wit_2 : arr_sum_safety_wit_2
  proof_of_arr_sum_safety_wit_4 : arr_sum_safety_wit_4
  proof_of_arr_sum_safety_wit_5 : arr_sum_safety_wit_5
  proof_of_arr_sum_partial_solve_wit_1 : arr_sum_partial_solve_wit_1
  proof_of_arr_sum_do_while_safety_wit_1 : arr_sum_do_while_safety_wit_1
  proof_of_arr_sum_do_while_safety_wit_2 : arr_sum_do_while_safety_wit_2
  proof_of_arr_sum_do_while_safety_wit_3 : arr_sum_do_while_safety_wit_3
  proof_of_arr_sum_do_while_safety_wit_4 : arr_sum_do_while_safety_wit_4
  proof_of_arr_sum_do_while_safety_wit_5 : arr_sum_do_while_safety_wit_5
  proof_of_arr_sum_do_while_safety_wit_6 : arr_sum_do_while_safety_wit_6
  proof_of_arr_sum_do_while_safety_wit_7 : arr_sum_do_while_safety_wit_7
  proof_of_arr_sum_do_while_partial_solve_wit_1 : arr_sum_do_while_partial_solve_wit_1
  proof_of_arr_sum_do_while_partial_solve_wit_2 : arr_sum_do_while_partial_solve_wit_2
  proof_of_arr_sum_for_safety_wit_1 : arr_sum_for_safety_wit_1
  proof_of_arr_sum_for_safety_wit_2 : arr_sum_for_safety_wit_2
  proof_of_arr_sum_for_safety_wit_4 : arr_sum_for_safety_wit_4
  proof_of_arr_sum_for_safety_wit_5 : arr_sum_for_safety_wit_5
  proof_of_arr_sum_for_partial_solve_wit_1 : arr_sum_for_partial_solve_wit_1
  proof_of_arr_sum_which_implies_safety_wit_1 : arr_sum_which_implies_safety_wit_1
  proof_of_arr_sum_which_implies_safety_wit_2 : arr_sum_which_implies_safety_wit_2
  proof_of_arr_sum_which_implies_safety_wit_4 : arr_sum_which_implies_safety_wit_4
  proof_of_arr_sum_which_implies_safety_wit_5 : arr_sum_which_implies_safety_wit_5
  proof_of_arr_sum_which_implies_partial_solve_wit_1 : arr_sum_which_implies_partial_solve_wit_1
  proof_of_arr_sum_update_safety_wit_1 : arr_sum_update_safety_wit_1
  proof_of_arr_sum_update_safety_wit_2 : arr_sum_update_safety_wit_2
  proof_of_arr_sum_update_safety_wit_4 : arr_sum_update_safety_wit_4
  proof_of_arr_sum_update_safety_wit_5 : arr_sum_update_safety_wit_5
  proof_of_arr_sum_update_safety_wit_6 : arr_sum_update_safety_wit_6
  proof_of_arr_sum_update_partial_solve_wit_1 : arr_sum_update_partial_solve_wit_1
  proof_of_arr_sum_update_partial_solve_wit_2 : arr_sum_update_partial_solve_wit_2
  proof_of_arr_sum_pointer_safety_wit_1 : arr_sum_pointer_safety_wit_1
  proof_of_arr_sum_pointer_safety_wit_2 : arr_sum_pointer_safety_wit_2
  proof_of_arr_sum_pointer_safety_wit_3 : arr_sum_pointer_safety_wit_3
  proof_of_arr_sum_pointer_safety_wit_5 : arr_sum_pointer_safety_wit_5
  proof_of_arr_sum_pointer_safety_wit_6 : arr_sum_pointer_safety_wit_6
  proof_of_arr_sum_pointer_partial_solve_wit_1 : arr_sum_pointer_partial_solve_wit_1
  proof_of_arr_sum_safety_wit_3 : arr_sum_safety_wit_3
  proof_of_arr_sum_entail_wit_1 : arr_sum_entail_wit_1
  proof_of_arr_sum_entail_wit_2 : arr_sum_entail_wit_2
  proof_of_arr_sum_return_wit_1 : arr_sum_return_wit_1
  proof_of_arr_sum_do_while_safety_wit_8 : arr_sum_do_while_safety_wit_8
  proof_of_arr_sum_do_while_entail_wit_1 : arr_sum_do_while_entail_wit_1
  proof_of_arr_sum_do_while_entail_wit_2 : arr_sum_do_while_entail_wit_2
  proof_of_arr_sum_do_while_return_wit_1 : arr_sum_do_while_return_wit_1
  proof_of_arr_sum_for_safety_wit_3 : arr_sum_for_safety_wit_3
  proof_of_arr_sum_for_entail_wit_1 : arr_sum_for_entail_wit_1
  proof_of_arr_sum_for_entail_wit_2 : arr_sum_for_entail_wit_2
  proof_of_arr_sum_for_return_wit_1 : arr_sum_for_return_wit_1
  proof_of_arr_sum_which_implies_safety_wit_3 : arr_sum_which_implies_safety_wit_3
  proof_of_arr_sum_which_implies_entail_wit_1 : arr_sum_which_implies_entail_wit_1
  proof_of_arr_sum_which_implies_entail_wit_2 : arr_sum_which_implies_entail_wit_2
  proof_of_arr_sum_which_implies_return_wit_1 : arr_sum_which_implies_return_wit_1
  proof_of_arr_sum_update_safety_wit_3 : arr_sum_update_safety_wit_3
  proof_of_arr_sum_update_entail_wit_1 : arr_sum_update_entail_wit_1
  proof_of_arr_sum_update_entail_wit_2 : arr_sum_update_entail_wit_2
  proof_of_arr_sum_update_return_wit_1 : arr_sum_update_return_wit_1
  proof_of_arr_sum_pointer_safety_wit_4 : arr_sum_pointer_safety_wit_4
  proof_of_arr_sum_pointer_entail_wit_1 : arr_sum_pointer_entail_wit_1
  proof_of_arr_sum_pointer_entail_wit_2 : arr_sum_pointer_entail_wit_2
  proof_of_arr_sum_pointer_entail_wit_3 : arr_sum_pointer_entail_wit_3
  proof_of_arr_sum_pointer_return_wit_1 : arr_sum_pointer_return_wit_1

end SimpleC.EE.QCP_demos_LLM.generated.sum_goal
