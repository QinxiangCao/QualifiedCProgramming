import SimpleC.SL.LeanPrinterPrelude


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal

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

noncomputable def exgcd_safety_wit_1 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (INT_MIN < a)) (PreH2 : (a <= INT_MAX)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |->_)
  ** ((y) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def exgcd_safety_wit_2 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (b = (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |->_)
  ** ((y) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def exgcd_safety_wit_3 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (a < (0 : Int))) (PreH2 : (b = (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |->_)
  ** ((y) # Int |->_)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def exgcd_safety_wit_4 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (a < (0 : Int))) (PreH2 : (b = (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |->_)
  ** ((y) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def exgcd_safety_wit_5 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (a >= (0 : Int))) (PreH2 : (b = (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |->_)
  ** ((y) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def exgcd_safety_wit_6 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (a = (0 : Int))) (PreH2 : (a >= (0 : Int))) (PreH3 : (b = (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |->_)
  ** ((y) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def exgcd_safety_wit_7 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (a >= (0 : Int))) (PreH3 : (b = (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |->_)
  ** ((y) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def exgcd_safety_wit_8 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (a < (0 : Int))) (PreH2 : (b = (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |-> ((-1)))
  ** ((y) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def exgcd_safety_wit_9 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (a = (0 : Int))) (PreH2 : (a >= (0 : Int))) (PreH3 : (b = (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |-> ((0 : Int)))
  ** ((y) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def exgcd_safety_wit_10 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (a >= (0 : Int))) (PreH3 : (b = (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |-> (1))
  ** ((y) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def exgcd_safety_wit_11 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (b ≠ (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) ,
  ((( &( "g" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |->_)
  ** ((y) # Int |->_)
|--
  “ ((a ≠ (INT_MIN)) ∨ (b ≠ (-1))) ” &&
  “ (b ≠ (0 : Int)) ”

noncomputable def exgcd_safety_wit_12 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) = (0 : Int))) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = (0 : Int))) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((x_v - ((Z.quot a b) * y_v)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x_v - ((Z.quot a b) * y_v))) ”

noncomputable def exgcd_safety_wit_13 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) = (0 : Int))) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = (0 : Int))) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (((Z.quot a b) * y_v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot a b) * y_v)) ”

noncomputable def exgcd_safety_wit_14 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) = (0 : Int))) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = (0 : Int))) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((a ≠ (INT_MIN)) ∨ (b ≠ (-1))) ” &&
  “ (b ≠ (0 : Int)) ”

noncomputable def exgcd_safety_wit_15 : Prop :=
  (
forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((x_v - ((Z.quot a b) * y_v)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x_v - ((Z.quot a b) * y_v))) ”
) ∨
(
forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((x_v - ((Z.quot a b) * y_v)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x_v - ((Z.quot a b) * y_v))) ”
)

noncomputable def exgcd_safety_wit_15_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((x_v - ((Z.quot a b) * y_v)) <= INT_MAX) ”

noncomputable def exgcd_safety_wit_15_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((INT_MIN) <= (x_v - ((Z.quot a b) * y_v))) ”

noncomputable def exgcd_safety_wit_16 : Prop :=
  (
forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (((Z.quot a b) * y_v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot a b) * y_v)) ”
) ∨
(
forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (((Z.quot a b) * y_v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot a b) * y_v)) ”
)

noncomputable def exgcd_safety_wit_16_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (((Z.quot a b) * y_v) <= INT_MAX) ”

noncomputable def exgcd_safety_wit_16_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((INT_MIN) <= ((Z.quot a b) * y_v)) ”

noncomputable def exgcd_safety_wit_17 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((a ≠ (INT_MIN)) ∨ (b ≠ (-1))) ” &&
  “ (b ≠ (0 : Int)) ”

noncomputable def exgcd_safety_wit_18 : Prop :=
  (
forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((x_v - ((Z.quot a b) * y_v)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x_v - ((Z.quot a b) * y_v))) ”
) ∨
(
forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((x_v - ((Z.quot a b) * y_v)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x_v - ((Z.quot a b) * y_v))) ”
)

noncomputable def exgcd_safety_wit_18_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((x_v - ((Z.quot a b) * y_v)) <= INT_MAX) ”

noncomputable def exgcd_safety_wit_18_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((INT_MIN) <= (x_v - ((Z.quot a b) * y_v))) ”

noncomputable def exgcd_safety_wit_19 : Prop :=
  (
forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (((Z.quot a b) * y_v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot a b) * y_v)) ”
) ∨
(
forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (((Z.quot a b) * y_v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot a b) * y_v)) ”
)

noncomputable def exgcd_safety_wit_19_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (((Z.quot a b) * y_v) <= INT_MAX) ”

noncomputable def exgcd_safety_wit_19_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((INT_MIN) <= ((Z.quot a b) * y_v)) ”

noncomputable def exgcd_safety_wit_20 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> (x_v))
  ** ((x) # Int |-> (y_v))
  ** ((( &( "g" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((a ≠ (INT_MIN)) ∨ (b ≠ (-1))) ” &&
  “ (b ≠ (0 : Int)) ”

noncomputable def exgcd_return_wit_1 : Prop :=
  (
forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) = (0 : Int))) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = (0 : Int))) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)) ,
  ((y) # Int |-> ((x_v - ((Z.quot a b) * y_v))))
  ** ((x) # Int |-> (y_v))
|--
  EX x_v_2 : Int, EX y_v_2 : Int,
  “ (retval = (Zgcd (a) (b))) ” &&
  “ (((a * x_v_2) + (b * y_v_2)) = (Zgcd (a) (b))) ” &&
  “ (b ≠ (0 : Int)) ” &&
  “ ((Z.rem a b) = (0 : Int)) ” &&
  “ (x_v_2 = (0 : Int)) ” &&
  “ ((Zabs (y_v_2)) <= 1) ”
  &&  ((x) # Int |-> (x_v_2))
  ** ((y) # Int |-> (y_v_2))
) ∨
(
forall (a : Int) (b : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) = (0 : Int))) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = (0 : Int))) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)) ,
  TT && emp 
|--
  “ ((Zabs ((x_v - ((Z.quot a b) * (0 : Int))))) <= 1) ” &&
  “ (((a * (0 : Int)) + (b * (x_v - ((Z.quot a b) * (0 : Int))))) = (Zgcd (a) (b))) ” &&
  “ (retval = (Zgcd (a) (b))) ”
  &&  emp
)

noncomputable def exgcd_return_wit_1_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) = (0 : Int))) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = (0 : Int))) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)) ,
  ((Zabs ((x_v - ((Z.quot a b) * (0 : Int))))) <= 1)

noncomputable def exgcd_return_wit_1_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) = (0 : Int))) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = (0 : Int))) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)) ,
  (((a * (0 : Int)) + (b * (x_v - ((Z.quot a b) * (0 : Int))))) = (Zgcd (a) (b)))

noncomputable def exgcd_return_wit_1_split_goal_3 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) = (0 : Int))) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = (0 : Int))) (PreH6 : (b ≠ (0 : Int))) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)) ,
  (retval = (Zgcd (a) (b)))

noncomputable def exgcd_return_wit_2 : Prop :=
  (
forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> ((x_v - ((Z.quot a b) * y_v))))
  ** ((x) # Int |-> (y_v))
|--
  EX x_v_2 : Int, EX y_v_2 : Int,
  “ (retval = (Zgcd (a) (b))) ” &&
  “ (((a * x_v_2) + (b * y_v_2)) = (Zgcd (a) (b))) ” &&
  “ (b ≠ (0 : Int)) ” &&
  “ ((Z.rem a b) ≠ (0 : Int)) ” &&
  “ ((Zabs (x_v_2)) <= (Z.quot (Zabs (b)) (Zgcd (a) (b)))) ” &&
  “ ((Zabs (y_v_2)) <= (Z.quot (Zabs (a)) (Zgcd (a) (b)))) ”
  &&  ((x) # Int |-> (x_v_2))
  ** ((y) # Int |-> (y_v_2))
) ∨
(
forall (a : Int) (b : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  TT && emp 
|--
  “ ((Zabs (((0 : Int) - ((Z.quot a b) * y_v)))) <= (Z.quot (Zabs (a)) (Zgcd (a) (b)))) ” &&
  “ ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (a) (b)))) ” &&
  “ (((a * y_v) + (b * ((0 : Int) - ((Z.quot a b) * y_v)))) = (Zgcd (a) (b))) ” &&
  “ (retval = (Zgcd (a) (b))) ”
  &&  emp
)

noncomputable def exgcd_return_wit_2_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((Zabs (((0 : Int) - ((Z.quot a b) * y_v)))) <= (Z.quot (Zabs (a)) (Zgcd (a) (b))))

noncomputable def exgcd_return_wit_2_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (a) (b))))

noncomputable def exgcd_return_wit_2_split_goal_3 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  (((a * y_v) + (b * ((0 : Int) - ((Z.quot a b) * y_v)))) = (Zgcd (a) (b)))

noncomputable def exgcd_return_wit_2_split_goal_4 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) = (0 : Int))) (PreH5 : (x_v = (0 : Int))) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  (retval = (Zgcd (a) (b)))

noncomputable def exgcd_return_wit_3 : Prop :=
  (
forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((y) # Int |-> ((x_v - ((Z.quot a b) * y_v))))
  ** ((x) # Int |-> (y_v))
|--
  EX x_v_2 : Int, EX y_v_2 : Int,
  “ (retval = (Zgcd (a) (b))) ” &&
  “ (((a * x_v_2) + (b * y_v_2)) = (Zgcd (a) (b))) ” &&
  “ (b ≠ (0 : Int)) ” &&
  “ ((Z.rem a b) ≠ (0 : Int)) ” &&
  “ ((Zabs (x_v_2)) <= (Z.quot (Zabs (b)) (Zgcd (a) (b)))) ” &&
  “ ((Zabs (y_v_2)) <= (Z.quot (Zabs (a)) (Zgcd (a) (b)))) ”
  &&  ((x) # Int |-> (x_v_2))
  ** ((y) # Int |-> (y_v_2))
) ∨
(
forall (a : Int) (b : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  TT && emp 
|--
  “ ((Zabs ((x_v - ((Z.quot a b) * y_v)))) <= (Z.quot (Zabs (a)) (Zgcd (a) (b)))) ” &&
  “ ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (a) (b)))) ” &&
  “ (((a * y_v) + (b * (x_v - ((Z.quot a b) * y_v)))) = (Zgcd (a) (b))) ” &&
  “ (retval = (Zgcd (a) (b))) ”
  &&  emp
)

noncomputable def exgcd_return_wit_3_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((Zabs ((x_v - ((Z.quot a b) * y_v)))) <= (Z.quot (Zabs (a)) (Zgcd (a) (b))))

noncomputable def exgcd_return_wit_3_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (a) (b))))

noncomputable def exgcd_return_wit_3_split_goal_3 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  (((a * y_v) + (b * (x_v - ((Z.quot a b) * y_v)))) = (Zgcd (a) (b)))

noncomputable def exgcd_return_wit_3_split_goal_4 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) (x_v : Int) (y_v : Int) ,
forall (PreH1 : (retval = (Zgcd (b) ((Z.rem a b))))) (PreH2 : (((b * x_v) + ((Z.rem a b) * y_v)) = (Zgcd (b) ((Z.rem a b))))) (PreH3 : ((Z.rem a b) ≠ (0 : Int))) (PreH4 : ((Z.rem b (Z.rem a b)) ≠ (0 : Int))) (PreH5 : ((Zabs (x_v)) <= (Z.quot (Zabs ((Z.rem a b))) (Zgcd (b) ((Z.rem a b)))))) (PreH6 : ((Zabs (y_v)) <= (Z.quot (Zabs (b)) (Zgcd (b) ((Z.rem a b)))))) (PreH7 : (b ≠ (0 : Int))) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)) ,
  (retval = (Zgcd (a) (b)))

noncomputable def exgcd_return_wit_4 : Prop :=
  (
forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a < (0 : Int))) (PreH3 : (b = (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) ,
  ((x) # Int |-> ((-1)))
  ** ((y) # Int |-> ((0 : Int)))
|--
  EX x_v : Int, EX y_v : Int,
  “ (retval = (Zgcd (a) (b))) ” &&
  “ (((a * x_v) + (b * y_v)) = (Zgcd (a) (b))) ” &&
  “ (b = (0 : Int)) ” &&
  “ ((Zabs (x_v)) <= 1) ” &&
  “ (y_v = (0 : Int)) ”
  &&  ((x) # Int |-> (x_v))
  ** ((y) # Int |-> (y_v))
) ∨
(
forall (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a < (0 : Int))) (PreH3 : (b = (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) ,
  TT && emp 
|--
  “ ((Zabs ((-1))) <= 1) ” &&
  “ (((a * (-1)) + ((0 : Int) * (0 : Int))) = (Zgcd (a) ((0 : Int)))) ” &&
  “ (retval = (Zgcd (a) ((0 : Int)))) ”
  &&  emp
)

noncomputable def exgcd_return_wit_4_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a < (0 : Int))) (PreH3 : (b = (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) ,
  ((Zabs ((-1))) <= 1)

noncomputable def exgcd_return_wit_4_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a < (0 : Int))) (PreH3 : (b = (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) ,
  (((a * (-1)) + ((0 : Int) * (0 : Int))) = (Zgcd (a) ((0 : Int))))

noncomputable def exgcd_return_wit_4_split_goal_3 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a < (0 : Int))) (PreH3 : (b = (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) ,
  (retval = (Zgcd (a) ((0 : Int))))

noncomputable def exgcd_return_wit_5 : Prop :=
  (
forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a = (0 : Int))) (PreH3 : (a >= (0 : Int))) (PreH4 : (b = (0 : Int))) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)) ,
  ((x) # Int |-> ((0 : Int)))
  ** ((y) # Int |-> ((0 : Int)))
|--
  EX x_v : Int, EX y_v : Int,
  “ (retval = (Zgcd (a) (b))) ” &&
  “ (((a * x_v) + (b * y_v)) = (Zgcd (a) (b))) ” &&
  “ (b = (0 : Int)) ” &&
  “ ((Zabs (x_v)) <= 1) ” &&
  “ (y_v = (0 : Int)) ”
  &&  ((x) # Int |-> (x_v))
  ** ((y) # Int |-> (y_v))
) ∨
(
forall (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a = (0 : Int))) (PreH3 : (a >= (0 : Int))) (PreH4 : (b = (0 : Int))) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)) ,
  TT && emp 
|--
  “ ((Zabs ((0 : Int))) <= 1) ” &&
  “ ((((0 : Int) * (0 : Int)) + ((0 : Int) * (0 : Int))) = (Zgcd ((0 : Int)) ((0 : Int)))) ” &&
  “ (retval = (Zgcd ((0 : Int)) ((0 : Int)))) ”
  &&  emp
)

noncomputable def exgcd_return_wit_5_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a = (0 : Int))) (PreH3 : (a >= (0 : Int))) (PreH4 : (b = (0 : Int))) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)) ,
  ((Zabs ((0 : Int))) <= 1)

noncomputable def exgcd_return_wit_5_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a = (0 : Int))) (PreH3 : (a >= (0 : Int))) (PreH4 : (b = (0 : Int))) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)) ,
  ((((0 : Int) * (0 : Int)) + ((0 : Int) * (0 : Int))) = (Zgcd ((0 : Int)) ((0 : Int))))

noncomputable def exgcd_return_wit_5_split_goal_3 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a = (0 : Int))) (PreH3 : (a >= (0 : Int))) (PreH4 : (b = (0 : Int))) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)) ,
  (retval = (Zgcd ((0 : Int)) ((0 : Int))))

noncomputable def exgcd_return_wit_6 : Prop :=
  (
forall (a : Int) (b : Int) (x : Int) (y : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (a >= (0 : Int))) (PreH4 : (b = (0 : Int))) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)) ,
  ((x) # Int |-> (1))
  ** ((y) # Int |-> ((0 : Int)))
|--
  EX x_v : Int, EX y_v : Int,
  “ (retval = (Zgcd (a) (b))) ” &&
  “ (((a * x_v) + (b * y_v)) = (Zgcd (a) (b))) ” &&
  “ (b = (0 : Int)) ” &&
  “ ((Zabs (x_v)) <= 1) ” &&
  “ (y_v = (0 : Int)) ”
  &&  ((x) # Int |-> (x_v))
  ** ((y) # Int |-> (y_v))
) ∨
(
forall (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (a >= (0 : Int))) (PreH4 : (b = (0 : Int))) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)) ,
  TT && emp 
|--
  “ ((Zabs (1)) <= 1) ” &&
  “ (((a * 1) + ((0 : Int) * (0 : Int))) = (Zgcd (a) ((0 : Int)))) ” &&
  “ (retval = (Zgcd (a) ((0 : Int)))) ”
  &&  emp
)

noncomputable def exgcd_return_wit_6_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (a >= (0 : Int))) (PreH4 : (b = (0 : Int))) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)) ,
  ((Zabs (1)) <= 1)

noncomputable def exgcd_return_wit_6_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (a >= (0 : Int))) (PreH4 : (b = (0 : Int))) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)) ,
  (((a * 1) + ((0 : Int) * (0 : Int))) = (Zgcd (a) ((0 : Int))))

noncomputable def exgcd_return_wit_6_split_goal_3 : Prop :=
  forall (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (a >= (0 : Int))) (PreH4 : (b = (0 : Int))) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)) ,
  (retval = (Zgcd (a) ((0 : Int))))

noncomputable def exgcd_partial_solve_wit_1 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (a < (0 : Int))) (PreH2 : (b = (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) ,
  ((x) # Int |-> ((-1)))
  ** ((y) # Int |-> ((0 : Int)))
|--
  “ (INT_MIN < a) ” &&
  “ (a <= INT_MAX) ” &&
  “ (a < (0 : Int)) ” &&
  “ (b = (0 : Int)) ” &&
  “ (INT_MIN < a) ” &&
  “ (a <= INT_MAX) ” &&
  “ (INT_MIN < b) ” &&
  “ (b <= INT_MAX) ”
  &&  ((x) # Int |-> ((-1)))
  ** ((y) # Int |-> ((0 : Int)))

noncomputable def exgcd_partial_solve_wit_2 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (a = (0 : Int))) (PreH2 : (a >= (0 : Int))) (PreH3 : (b = (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) ,
  ((x) # Int |-> ((0 : Int)))
  ** ((y) # Int |-> ((0 : Int)))
|--
  “ (INT_MIN < a) ” &&
  “ (a <= INT_MAX) ” &&
  “ (a = (0 : Int)) ” &&
  “ (a >= (0 : Int)) ” &&
  “ (b = (0 : Int)) ” &&
  “ (INT_MIN < a) ” &&
  “ (a <= INT_MAX) ” &&
  “ (INT_MIN < b) ” &&
  “ (b <= INT_MAX) ”
  &&  ((x) # Int |-> ((0 : Int)))
  ** ((y) # Int |-> ((0 : Int)))

noncomputable def exgcd_partial_solve_wit_3 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (a >= (0 : Int))) (PreH3 : (b = (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) ,
  ((x) # Int |-> (1))
  ** ((y) # Int |-> ((0 : Int)))
|--
  “ (INT_MIN < a) ” &&
  “ (a <= INT_MAX) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (a >= (0 : Int)) ” &&
  “ (b = (0 : Int)) ” &&
  “ (INT_MIN < a) ” &&
  “ (a <= INT_MAX) ” &&
  “ (INT_MIN < b) ” &&
  “ (b <= INT_MAX) ”
  &&  ((x) # Int |-> (1))
  ** ((y) # Int |-> ((0 : Int)))

noncomputable def exgcd_partial_solve_wit_4_pure : Prop :=
  (
forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (b ≠ (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) ,
  ((( &( "g" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |->_)
  ** ((y) # Int |->_)
|--
  “ ((Z.rem a b) <= INT_MAX) ” &&
  “ (INT_MIN < (Z.rem a b)) ”
) ∨
(
forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (b >= INT_MIN)) (PreH2 : (a >= INT_MIN)) (PreH3 : (b ≠ (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) ,
  ((( &( "g" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |->_)
  ** ((y) # Int |->_)
|--
  “ (INT_MIN < (Z.rem a b)) ” &&
  “ ((Z.rem a b) <= INT_MAX) ”
)

noncomputable def exgcd_partial_solve_wit_4_pure_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (b >= INT_MIN)) (PreH2 : (a >= INT_MIN)) (PreH3 : (b ≠ (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) ,
  ((( &( "g" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |->_)
  ** ((y) # Int |->_)
|--
  “ (INT_MIN < (Z.rem a b)) ”

noncomputable def exgcd_partial_solve_wit_4_pure_split_goal_2 : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (b >= INT_MIN)) (PreH2 : (a >= INT_MIN)) (PreH3 : (b ≠ (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) ,
  ((( &( "g" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((x) # Int |->_)
  ** ((y) # Int |->_)
|--
  “ ((Z.rem a b) <= INT_MAX) ”

noncomputable def exgcd_partial_solve_wit_4_aux : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
forall (PreH1 : (b ≠ (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) ,
  ((x) # Int |->_)
  ** ((y) # Int |->_)
|--
  “ (INT_MIN < b) ” &&
  “ (b <= INT_MAX) ” &&
  “ (INT_MIN < (Z.rem a b)) ” &&
  “ ((Z.rem a b) <= INT_MAX) ” &&
  “ (b ≠ (0 : Int)) ” &&
  “ (INT_MIN < a) ” &&
  “ (a <= INT_MAX) ” &&
  “ (INT_MIN < b) ” &&
  “ (b <= INT_MAX) ”
  &&  ((y) # Int |->_)
  ** ((x) # Int |->_)

noncomputable def exgcd_partial_solve_wit_4 : Prop := exgcd_partial_solve_wit_4_pure -> exgcd_partial_solve_wit_4_aux

noncomputable def exgcd_Proof_entail_Inter : Prop :=
  forall (a : Int) (b : Int) (x : Int) (y : Int) ,
  (“ (INT_MIN < a) ” &&
  “ (a <= INT_MAX) ” &&
  “ (INT_MIN < b) ” &&
  “ (b <= INT_MAX) ”
  &&  ((x) # Int |->_)
  ** ((y) # Int |->_))
|--
  (“ (INT_MIN < a) ” &&
  “ (a <= INT_MAX) ” &&
  “ (INT_MIN < b) ” &&
  “ (b <= INT_MAX) ”
  &&  ((x) # Int |->_)
  ** ((y) # Int |->_))
  **
  (ALL retval : Int,
  ((EX x_v_2 : Int, EX y_v_2 : Int,
  “ (retval = (Zgcd (a) (b))) ” &&
  “ (((a * x_v_2) + (b * y_v_2)) = (Zgcd (a) (b))) ” &&
  “ (b = (0 : Int)) ” &&
  “ ((Zabs (x_v_2)) <= 1) ” &&
  “ (y_v_2 = (0 : Int)) ”
  &&  ((x) # Int |-> (x_v_2))
  ** ((y) # Int |-> (y_v_2)))
  ||
  (EX x_v_3 : Int, EX y_v_3 : Int,
  “ (retval = (Zgcd (a) (b))) ” &&
  “ (((a * x_v_3) + (b * y_v_3)) = (Zgcd (a) (b))) ” &&
  “ (b ≠ (0 : Int)) ” &&
  “ ((Z.rem a b) = (0 : Int)) ” &&
  “ (x_v_3 = (0 : Int)) ” &&
  “ ((Zabs (y_v_3)) <= 1) ”
  &&  ((x) # Int |-> (x_v_3))
  ** ((y) # Int |-> (y_v_3)))
  ||
  (EX x_v_4 : Int, EX y_v_4 : Int,
  “ (retval = (Zgcd (a) (b))) ” &&
  “ (((a * x_v_4) + (b * y_v_4)) = (Zgcd (a) (b))) ” &&
  “ (b ≠ (0 : Int)) ” &&
  “ ((Z.rem a b) ≠ (0 : Int)) ” &&
  “ ((Zabs (x_v_4)) <= (Z.quot (Zabs (b)) (Zgcd (a) (b)))) ” &&
  “ ((Zabs (y_v_4)) <= (Z.quot (Zabs (a)) (Zgcd (a) (b)))) ”
  &&  ((x) # Int |-> (x_v_4))
  ** ((y) # Int |-> (y_v_4))))
  -*
  (EX x_v : Int, EX y_v : Int,
  “ (retval = (Zgcd (a) (b))) ” &&
  “ (((a * x_v) + (b * y_v)) = (Zgcd (a) (b))) ”
  &&  ((x) # Int |-> (x_v))
  ** ((y) # Int |-> (y_v))))


structure VC_Correct : Type where
  proof_of_exgcd_safety_wit_1 : exgcd_safety_wit_1
  proof_of_exgcd_safety_wit_2 : exgcd_safety_wit_2
  proof_of_exgcd_safety_wit_3 : exgcd_safety_wit_3
  proof_of_exgcd_safety_wit_4 : exgcd_safety_wit_4
  proof_of_exgcd_safety_wit_5 : exgcd_safety_wit_5
  proof_of_exgcd_safety_wit_6 : exgcd_safety_wit_6
  proof_of_exgcd_safety_wit_7 : exgcd_safety_wit_7
  proof_of_exgcd_safety_wit_8 : exgcd_safety_wit_8
  proof_of_exgcd_safety_wit_9 : exgcd_safety_wit_9
  proof_of_exgcd_safety_wit_10 : exgcd_safety_wit_10
  proof_of_exgcd_safety_wit_11 : exgcd_safety_wit_11
  proof_of_exgcd_safety_wit_12 : exgcd_safety_wit_12
  proof_of_exgcd_safety_wit_13 : exgcd_safety_wit_13
  proof_of_exgcd_safety_wit_14 : exgcd_safety_wit_14
  proof_of_exgcd_safety_wit_17 : exgcd_safety_wit_17
  proof_of_exgcd_safety_wit_20 : exgcd_safety_wit_20
  proof_of_exgcd_partial_solve_wit_1 : exgcd_partial_solve_wit_1
  proof_of_exgcd_partial_solve_wit_2 : exgcd_partial_solve_wit_2
  proof_of_exgcd_partial_solve_wit_3 : exgcd_partial_solve_wit_3
  proof_of_exgcd_partial_solve_wit_4 : exgcd_partial_solve_wit_4
  proof_of_exgcd_safety_wit_15 : exgcd_safety_wit_15
  proof_of_exgcd_safety_wit_16 : exgcd_safety_wit_16
  proof_of_exgcd_safety_wit_18 : exgcd_safety_wit_18
  proof_of_exgcd_safety_wit_19 : exgcd_safety_wit_19
  proof_of_exgcd_return_wit_1 : exgcd_return_wit_1
  proof_of_exgcd_return_wit_2 : exgcd_return_wit_2
  proof_of_exgcd_return_wit_3 : exgcd_return_wit_3
  proof_of_exgcd_return_wit_4 : exgcd_return_wit_4
  proof_of_exgcd_return_wit_5 : exgcd_return_wit_5
  proof_of_exgcd_return_wit_6 : exgcd_return_wit_6
  proof_of_exgcd_partial_solve_wit_4_pure : exgcd_partial_solve_wit_4_pure
  proof_of_exgcd_Proof_entail_Inter : exgcd_Proof_entail_Inter

end SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal
