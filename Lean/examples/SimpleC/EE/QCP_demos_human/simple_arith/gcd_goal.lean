import SimpleC.SL.LeanPrinterPrelude


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal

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

noncomputable def gcd_safety_wit_1 : Prop :=
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (y >= INT_MIN)) (PreH4 : (INT_MIN < x)) (PreH5 : (INT_MIN < y)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def gcd_safety_wit_2 : Prop :=
  forall (x : Int) (y : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x <= INT_MAX)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (INT_MIN < x)) (PreH6 : (INT_MIN < y)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ ((x ≠ (INT_MIN)) ∨ (y ≠ (-1))) ” &&
  “ (y ≠ (0 : Int)) ”

noncomputable def gcd_entail_wit_1 : Prop :=
  forall (x : Int) (y : Int) ,
forall (PreH1 : (INT_MIN < x)) (PreH2 : (INT_MIN < y)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (x <= INT_MAX) ” &&
  “ (y <= INT_MAX) ” &&
  “ (y >= INT_MIN) ” &&
  “ (INT_MIN < x) ” &&
  “ (INT_MIN < y) ”
  &&  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))

noncomputable def gcd_return_wit_1 : Prop :=
  (
forall (x : Int) (y : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zgcd (y) ((Z.rem x y))))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)) ,
  TT && emp 
|--
  “ (retval = (Zgcd (x) (y))) ”
  &&  emp
) ∨
(
forall (x : Int) (y : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zgcd (y) ((Z.rem x y))))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)) ,
  TT && emp 
|--
  “ (retval = (Zgcd (x) (y))) ”
  &&  emp
)

noncomputable def gcd_return_wit_1_split_goal_1 : Prop :=
  forall (x : Int) (y : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zgcd (y) ((Z.rem x y))))) (PreH2 : (y ≠ (0 : Int))) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)) ,
  (retval = (Zgcd (x) (y)))

noncomputable def gcd_return_wit_2 : Prop :=
  (
forall (x : Int) (y : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (x)))) (PreH2 : (y = (0 : Int))) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)) ,
  TT && emp 
|--
  “ (retval = (Zgcd (x) (y))) ”
  &&  emp
) ∨
(
forall (x : Int) (y : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (x)))) (PreH2 : (y = (0 : Int))) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)) ,
  TT && emp 
|--
  “ (retval = (Zgcd (x) ((0 : Int)))) ”
  &&  emp
)

noncomputable def gcd_return_wit_2_split_goal_1 : Prop :=
  forall (x : Int) (y : Int) (retval : Int) ,
forall (PreH1 : (retval = (Zabs (x)))) (PreH2 : (y = (0 : Int))) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)) ,
  (retval = (Zgcd (x) ((0 : Int))))

noncomputable def gcd_partial_solve_wit_1 : Prop :=
  forall (x : Int) (y : Int) ,
forall (PreH1 : (y = (0 : Int))) (PreH2 : (x <= INT_MAX)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (INT_MIN < x)) (PreH6 : (INT_MIN < y)) ,
  TT && emp 
|--
  “ (INT_MIN < x) ” &&
  “ (x <= INT_MAX) ” &&
  “ (y = (0 : Int)) ” &&
  “ (x <= INT_MAX) ” &&
  “ (y <= INT_MAX) ” &&
  “ (y >= INT_MIN) ” &&
  “ (INT_MIN < x) ” &&
  “ (INT_MIN < y) ”
  &&  emp

noncomputable def gcd_partial_solve_wit_2_pure : Prop :=
  (
forall (x : Int) (y : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x <= INT_MAX)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (INT_MIN < x)) (PreH6 : (INT_MIN < y)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (INT_MIN < (Z.rem x y)) ”
) ∨
(
forall (x : Int) (y : Int) ,
forall (PreH1 : (x >= INT_MIN)) (PreH2 : (y ≠ (0 : Int))) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (INT_MIN < (Z.rem x y)) ”
)

noncomputable def gcd_partial_solve_wit_2_pure_split_goal_1 : Prop :=
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x >= INT_MIN)) (PreH2 : (y ≠ (0 : Int))) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (INT_MIN < (Z.rem x y)) ”

noncomputable def gcd_partial_solve_wit_2_aux : Prop :=
  forall (x : Int) (y : Int) ,
forall (PreH1 : (y ≠ (0 : Int))) (PreH2 : (x <= INT_MAX)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (INT_MIN < x)) (PreH6 : (INT_MIN < y)) ,
  TT && emp 
|--
  “ (INT_MIN < y) ” &&
  “ (INT_MIN < (Z.rem x y)) ” &&
  “ (y ≠ (0 : Int)) ” &&
  “ (x <= INT_MAX) ” &&
  “ (y <= INT_MAX) ” &&
  “ (y >= INT_MIN) ” &&
  “ (INT_MIN < x) ” &&
  “ (INT_MIN < y) ”
  &&  emp

noncomputable def gcd_partial_solve_wit_2 : Prop := gcd_partial_solve_wit_2_pure -> gcd_partial_solve_wit_2_aux


structure VC_Correct : Type where
  proof_of_gcd_safety_wit_1 : gcd_safety_wit_1
  proof_of_gcd_safety_wit_2 : gcd_safety_wit_2
  proof_of_gcd_entail_wit_1 : gcd_entail_wit_1
  proof_of_gcd_partial_solve_wit_1 : gcd_partial_solve_wit_1
  proof_of_gcd_partial_solve_wit_2 : gcd_partial_solve_wit_2
  proof_of_gcd_return_wit_1 : gcd_return_wit_1
  proof_of_gcd_return_wit_2 : gcd_return_wit_2
  proof_of_gcd_partial_solve_wit_2_pure : gcd_partial_solve_wit_2_pure

end SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal
