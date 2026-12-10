import SimpleC.SL.LeanPrinterPrelude


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.simple_arith.add_goal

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

noncomputable def add_safety_wit_1 : Prop :=
  forall (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x <= 100)) (PreH3 : ((0 : Int) <= y)) (PreH4 : (y <= 100)) ,
  ((( &( "z" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ ((x + y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + y)) ”

noncomputable def add_return_wit_1 : Prop :=
  forall (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x <= 100)) (PreH3 : ((0 : Int) <= y)) (PreH4 : (y <= 100)) ,
  TT && emp 
|--
  “ ((x + y) = (x + y)) ”
  &&  emp

noncomputable def slow_add_safety_wit_1 : Prop :=
  forall (x : Int) (y : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((0 : Int) <= x_2)) (PreH2 : (x_2 <= 100)) (PreH3 : ((0 : Int) <= y_2)) (PreH4 : (y_2 <= 200)) (PreH5 : ((x_2 + y_2) = (x + y))) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 100)) (PreH8 : ((0 : Int) <= y)) (PreH9 : (y <= 100)) ,
  ((( &( "x" ) )) # Int |-> (x_2))
  ** ((( &( "y" ) )) # Int |-> (y_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def slow_add_safety_wit_2 : Prop :=
  forall (x : Int) (y : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (x_2 > (0 : Int))) (PreH2 : ((0 : Int) <= x_2)) (PreH3 : (x_2 <= 100)) (PreH4 : ((0 : Int) <= y_2)) (PreH5 : (y_2 <= 200)) (PreH6 : ((x_2 + y_2) = (x + y))) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 100)) (PreH9 : ((0 : Int) <= y)) (PreH10 : (y <= 100)) ,
  ((( &( "x" ) )) # Int |-> (x_2))
  ** ((( &( "y" ) )) # Int |-> (y_2))
|--
  “ ((x_2 - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x_2 - 1)) ”

noncomputable def slow_add_safety_wit_3 : Prop :=
  forall (x : Int) (y : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (x_2 > (0 : Int))) (PreH2 : ((0 : Int) <= x_2)) (PreH3 : (x_2 <= 100)) (PreH4 : ((0 : Int) <= y_2)) (PreH5 : (y_2 <= 200)) (PreH6 : ((x_2 + y_2) = (x + y))) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 100)) (PreH9 : ((0 : Int) <= y)) (PreH10 : (y <= 100)) ,
  ((( &( "x" ) )) # Int |-> (x_2))
  ** ((( &( "y" ) )) # Int |-> (y_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def slow_add_safety_wit_4 : Prop :=
  forall (x : Int) (y : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (x_2 > (0 : Int))) (PreH2 : ((0 : Int) <= x_2)) (PreH3 : (x_2 <= 100)) (PreH4 : ((0 : Int) <= y_2)) (PreH5 : (y_2 <= 200)) (PreH6 : ((x_2 + y_2) = (x + y))) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 100)) (PreH9 : ((0 : Int) <= y)) (PreH10 : (y <= 100)) ,
  ((( &( "x" ) )) # Int |-> ((x_2 - 1)))
  ** ((( &( "y" ) )) # Int |-> (y_2))
|--
  “ ((y_2 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y_2 + 1)) ”

noncomputable def slow_add_safety_wit_5 : Prop :=
  forall (x : Int) (y : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (x_2 > (0 : Int))) (PreH2 : ((0 : Int) <= x_2)) (PreH3 : (x_2 <= 100)) (PreH4 : ((0 : Int) <= y_2)) (PreH5 : (y_2 <= 200)) (PreH6 : ((x_2 + y_2) = (x + y))) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 100)) (PreH9 : ((0 : Int) <= y)) (PreH10 : (y <= 100)) ,
  ((( &( "x" ) )) # Int |-> ((x_2 - 1)))
  ** ((( &( "y" ) )) # Int |-> (y_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def slow_add_entail_wit_1 : Prop :=
  forall (x : Int) (y : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x <= 100)) (PreH3 : ((0 : Int) <= y)) (PreH4 : (y <= 100)) ,
  TT && emp 
|--
  “ ((0 : Int) <= x) ” &&
  “ (x <= 100) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= 200) ” &&
  “ ((x + y) = (x + y)) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 100) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= 100) ”
  &&  emp

noncomputable def slow_add_entail_wit_2 : Prop :=
  forall (x : Int) (y : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (x_2 > (0 : Int))) (PreH2 : ((0 : Int) <= x_2)) (PreH3 : (x_2 <= 100)) (PreH4 : ((0 : Int) <= y_2)) (PreH5 : (y_2 <= 200)) (PreH6 : ((x_2 + y_2) = (x + y))) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 100)) (PreH9 : ((0 : Int) <= y)) (PreH10 : (y <= 100)) ,
  TT && emp 
|--
  “ ((0 : Int) <= (x_2 - 1)) ” &&
  “ ((x_2 - 1) <= 100) ” &&
  “ ((0 : Int) <= (y_2 + 1)) ” &&
  “ ((y_2 + 1) <= 200) ” &&
  “ (((x_2 - 1) + (y_2 + 1)) = (x + y)) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 100) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= 100) ”
  &&  emp

noncomputable def slow_add_return_wit_1 : Prop :=
  forall (x : Int) (y : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (x_2 <= (0 : Int))) (PreH2 : ((0 : Int) <= x_2)) (PreH3 : (x_2 <= 100)) (PreH4 : ((0 : Int) <= y_2)) (PreH5 : (y_2 <= 200)) (PreH6 : ((x_2 + y_2) = (x + y))) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 100)) (PreH9 : ((0 : Int) <= y)) (PreH10 : (y <= 100)) ,
  TT && emp 
|--
  “ (y_2 = (x + y)) ”
  &&  emp

noncomputable def add1_1_safety_wit_1 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x < INT_MAX)) ,
  ((( &( "y" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((x + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + 1)) ”

noncomputable def add1_1_safety_wit_2 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x < INT_MAX)) ,
  ((( &( "y" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def add1_1_return_wit_1 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (INT_MIN <= x)) (PreH2 : (x < INT_MAX)) ,
  TT && emp 
|--
  “ ((x + 1) = (x + 1)) ”
  &&  emp

noncomputable def add1_2_safety_wit_1 : Prop :=
  forall (v : Int) (x : Int) ,
forall (PreH1 : (INT_MIN <= v)) (PreH2 : (v < INT_MAX)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((x) # Int |-> (v))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def add1_2_safety_wit_2 : Prop :=
  forall (v : Int) (x : Int) ,
forall (PreH1 : (INT_MIN <= v)) (PreH2 : (v < INT_MAX)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((x) # Int |-> (v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def add1_2_return_wit_1 : Prop :=
  forall (v : Int) (x : Int) ,
forall (PreH1 : (INT_MIN <= v)) (PreH2 : (v < INT_MAX)) ,
  ((x) # Int |-> ((v + 1)))
|--
  EX x_v : Int,
  “ (x_v = (v + 1)) ”
  &&  ((x) # Int |-> (x_v))

noncomputable def add1_3_safety_wit_1 : Prop :=
  forall (v : Int) (x : Int) (x_v : Int) ,
forall (PreH1 : (INT_MIN <= v)) (PreH2 : (v < INT_MAX)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((x) # Ptr |-> (x_v))
  ** ((x_v) # Int |-> (v))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def add1_3_safety_wit_2 : Prop :=
  forall (v : Int) (x : Int) (x_v : Int) ,
forall (PreH1 : (INT_MIN <= v)) (PreH2 : (v < INT_MAX)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((x) # Ptr |-> (x_v))
  ** ((x_v) # Int |-> (v))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def add1_3_return_wit_1 : Prop :=
  forall (v : Int) (x : Int) (x_v : Int) ,
forall (PreH1 : (INT_MIN <= v)) (PreH2 : (v < INT_MAX)) ,
  ((x) # Ptr |-> (x_v))
  ** ((x_v) # Int |-> ((v + 1)))
|--
  EX x_v_2 : Int, EX x_v_v : Int,
  “ (x_v_v = (v + 1)) ”
  &&  ((x) # Ptr |-> (x_v_2))
  ** ((x_v_2) # Int |-> (x_v_v))


structure VC_Correct : Type where
  proof_of_add_safety_wit_1 : add_safety_wit_1
  proof_of_add_return_wit_1 : add_return_wit_1
  proof_of_slow_add_safety_wit_1 : slow_add_safety_wit_1
  proof_of_slow_add_safety_wit_2 : slow_add_safety_wit_2
  proof_of_slow_add_safety_wit_3 : slow_add_safety_wit_3
  proof_of_slow_add_safety_wit_4 : slow_add_safety_wit_4
  proof_of_slow_add_safety_wit_5 : slow_add_safety_wit_5
  proof_of_slow_add_entail_wit_1 : slow_add_entail_wit_1
  proof_of_slow_add_entail_wit_2 : slow_add_entail_wit_2
  proof_of_slow_add_return_wit_1 : slow_add_return_wit_1
  proof_of_add1_1_safety_wit_1 : add1_1_safety_wit_1
  proof_of_add1_1_safety_wit_2 : add1_1_safety_wit_2
  proof_of_add1_1_return_wit_1 : add1_1_return_wit_1
  proof_of_add1_2_safety_wit_1 : add1_2_safety_wit_1
  proof_of_add1_2_safety_wit_2 : add1_2_safety_wit_2
  proof_of_add1_2_return_wit_1 : add1_2_return_wit_1
  proof_of_add1_3_safety_wit_1 : add1_3_safety_wit_1
  proof_of_add1_3_safety_wit_2 : add1_3_safety_wit_2
  proof_of_add1_3_return_wit_1 : add1_3_return_wit_1

end SimpleC.EE.QCP_demos_human.simple_arith.add_goal
