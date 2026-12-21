import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program
import SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program_spec
import SimpleC.EE.QCP_demos_tutorial.pos_int_pair_h_program
import SimpleC.EE.QCP_demos_tutorial.pos_int_pair_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program
open SimpleC.EE.QCP_demos_tutorial.pos_int_pair_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance pos_int_pair_goalSacContext : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private abbrev generatedRules : AggregateRules :=
  { toSeparationLogicSig := SacContext.rules,
    Arch := SacContext.arch, Endian := SacContext.endian }

private noncomputable abbrev generatedStoreString := generatedRules.store_string
private noncomputable abbrev generatedStoreStringLit := generatedRules.store_stringLit
private noncomputable abbrev charArray := naive_C_Rules.CharArray
private noncomputable abbrev charArray2 := naive_C_Rules.CharArray2
private noncomputable abbrev charArray3 := naive_C_Rules.CharArray3
private noncomputable abbrev charPtrArray2 := naive_C_Rules.CharPtrArray2
private noncomputable abbrev ucharArray := naive_C_Rules.UCharArray
private noncomputable abbrev ucharArray2 := naive_C_Rules.UCharArray2
private noncomputable abbrev ucharArray3 := naive_C_Rules.UCharArray3
private noncomputable abbrev ucharPtrArray2 := naive_C_Rules.UCharPtrArray2
private noncomputable abbrev shortArray := naive_C_Rules.ShortArray
private noncomputable abbrev shortArray2 := naive_C_Rules.ShortArray2
private noncomputable abbrev shortArray3 := naive_C_Rules.ShortArray3
private noncomputable abbrev shortPtrArray2 := naive_C_Rules.ShortPtrArray2
private noncomputable abbrev ushortArray := naive_C_Rules.UShortArray
private noncomputable abbrev ushortArray2 := naive_C_Rules.UShortArray2
private noncomputable abbrev ushortArray3 := naive_C_Rules.UShortArray3
private noncomputable abbrev ushortPtrArray2 := naive_C_Rules.UShortPtrArray2
private noncomputable abbrev intArray := naive_C_Rules.IntArray
private noncomputable abbrev intArray2 := naive_C_Rules.IntArray2
private noncomputable abbrev intArray3 := naive_C_Rules.IntArray3
private noncomputable abbrev intPtrArray2 := naive_C_Rules.IntPtrArray2
private noncomputable abbrev uintArray := naive_C_Rules.UIntArray
private noncomputable abbrev uintArray2 := naive_C_Rules.UIntArray2
private noncomputable abbrev uintArray3 := naive_C_Rules.UIntArray3
private noncomputable abbrev uintPtrArray2 := naive_C_Rules.UIntPtrArray2
private noncomputable abbrev int64Array := naive_C_Rules.Int64Array
private noncomputable abbrev int64Array2 := naive_C_Rules.Int64Array2
private noncomputable abbrev int64Array3 := naive_C_Rules.Int64Array3
private noncomputable abbrev int64PtrArray2 := naive_C_Rules.Int64PtrArray2
private noncomputable abbrev uint64Array := naive_C_Rules.UInt64Array
private noncomputable abbrev uint64Array2 := naive_C_Rules.UInt64Array2
private noncomputable abbrev uint64Array3 := naive_C_Rules.UInt64Array3
private noncomputable abbrev uint64PtrArray2 := naive_C_Rules.UInt64PtrArray2
private noncomputable abbrev boolArray := naive_C_Rules.BoolArray
private noncomputable abbrev boolArray2 := naive_C_Rules.BoolArray2
private noncomputable abbrev boolArray3 := naive_C_Rules.BoolArray3
private noncomputable abbrev int128Array := naive_C_Rules.Int128Array
private noncomputable abbrev int128Array2 := naive_C_Rules.Int128Array2
private noncomputable abbrev int128Array3 := naive_C_Rules.Int128Array3
private noncomputable abbrev uint128Array := naive_C_Rules.UInt128Array
private noncomputable abbrev uint128Array2 := naive_C_Rules.UInt128Array2
private noncomputable abbrev uint128Array3 := naive_C_Rules.UInt128Array3
private noncomputable abbrev floatArray := naive_C_Rules.FloatArray
private noncomputable abbrev floatArray2 := naive_C_Rules.FloatArray2
private noncomputable abbrev floatArray3 := naive_C_Rules.FloatArray3
private noncomputable abbrev doubleArray := naive_C_Rules.DoubleArray
private noncomputable abbrev doubleArray2 := naive_C_Rules.DoubleArray2
private noncomputable abbrev doubleArray3 := naive_C_Rules.DoubleArray3
private noncomputable abbrev longDoubleArray := naive_C_Rules.LongDoubleArray
private noncomputable abbrev longDoubleArray2 := naive_C_Rules.LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := naive_C_Rules.LongDoubleArray3
private noncomputable abbrev ptrArray := naive_C_Rules.PtrArray
private noncomputable abbrev ptrArray2 := naive_C_Rules.PtrArray2
private noncomputable abbrev ptrArray3 := naive_C_Rules.PtrArray3
private noncomputable abbrev ptrPtrArray2 := naive_C_Rules.PtrPtrArray2
private noncomputable abbrev store_string := naive_C_Rules.store_string

private noncomputable abbrev store_stringLit := naive_C_Rules.store_stringLit

noncomputable def diffx1_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (px : Int) (py : Int) (qx : Int) (qy : Int) (p : Int) (q : Int) ,
forall (PreH1 : (qy <= INT_MAX)) (PreH2 : (py <= INT_MAX)) (PreH3 : (qx <= INT_MAX)) (PreH4 : (px <= INT_MAX)) (PreH5 : (qy >= (0 : Int))) (PreH6 : (py >= (0 : Int))) (PreH7 : (qx >= (0 : Int))) (PreH8 : (px >= (0 : Int))) ,
  (store_pos_int_pair q qx qy)
  ** (store_pos_int_pair p px py)
  ** ((( &( "temp" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
|--
  “ ((px - qx) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (px - qx)) ”

noncomputable def diffx1_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (px : Int) (py : Int) (qx : Int) (qy : Int) (p : Int) (q : Int) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)
|--
  “ (qy <= INT_MAX) ” &&
  “ (py <= INT_MAX) ” &&
  “ (qx <= INT_MAX) ” &&
  “ (px <= INT_MAX) ” &&
  “ (qy >= (0 : Int)) ” &&
  “ (py >= (0 : Int)) ” &&
  “ (qx >= (0 : Int)) ” &&
  “ (px >= (0 : Int)) ”
  &&  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)

noncomputable def diffx1_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (px : Int) (py : Int) (qx : Int) (qy : Int) (p : Int) (q : Int) ,
forall (PreH1 : (qy <= INT_MAX)) (PreH2 : (py <= INT_MAX)) (PreH3 : (qx <= INT_MAX)) (PreH4 : (px <= INT_MAX)) (PreH5 : (qy >= (0 : Int))) (PreH6 : (py >= (0 : Int))) (PreH7 : (qx >= (0 : Int))) (PreH8 : (px >= (0 : Int))) ,
  (store_pos_int_pair q qx qy)
  ** (store_pos_int_pair p px py)
|--
  “ ((px - qx) = (px - qx)) ”
  &&  (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)

noncomputable def diffx1_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (px : Int) (py : Int) (qx : Int) (qy : Int) (p : Int) (q : Int) ,
forall (PreH1 : (qy <= INT_MAX)) (PreH2 : (py <= INT_MAX)) (PreH3 : (qx <= INT_MAX)) (PreH4 : (px <= INT_MAX)) (PreH5 : (qy >= (0 : Int))) (PreH6 : (py >= (0 : Int))) (PreH7 : (qx >= (0 : Int))) (PreH8 : (px >= (0 : Int))) ,
  (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)
|--
  “ (qy <= INT_MAX) ” &&
  “ (py <= INT_MAX) ” &&
  “ (qx <= INT_MAX) ” &&
  “ (px <= INT_MAX) ” &&
  “ (qy >= (0 : Int)) ” &&
  “ (py >= (0 : Int)) ” &&
  “ (qx >= (0 : Int)) ” &&
  “ (px >= (0 : Int)) ”
  &&  ((&(((p) # struct "int_pair") ->ₛ "a")) # Int |-> (px))
  ** (store_pos_int_pair_y_only p px py)
  ** (store_pos_int_pair q qx qy)

noncomputable def diffx1_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (px : Int) (py : Int) (qx : Int) (qy : Int) (p : Int) (q : Int) ,
forall (PreH1 : (qy <= INT_MAX)) (PreH2 : (py <= INT_MAX)) (PreH3 : (qx <= INT_MAX)) (PreH4 : (px <= INT_MAX)) (PreH5 : (qy >= (0 : Int))) (PreH6 : (py >= (0 : Int))) (PreH7 : (qx >= (0 : Int))) (PreH8 : (px >= (0 : Int))) ,
  (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)
|--
  “ (qy <= INT_MAX) ” &&
  “ (py <= INT_MAX) ” &&
  “ (qx <= INT_MAX) ” &&
  “ (px <= INT_MAX) ” &&
  “ (qy >= (0 : Int)) ” &&
  “ (py >= (0 : Int)) ” &&
  “ (qx >= (0 : Int)) ” &&
  “ (px >= (0 : Int)) ”
  &&  ((&(((q) # struct "int_pair") ->ₛ "a")) # Int |-> (qx))
  ** (store_pos_int_pair_y_only q qx qy)
  ** (store_pos_int_pair p px py)

noncomputable def diffx2_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (px : Int) (py : Int) (qx : Int) (qy : Int) (p : Int) (q : Int) ,
forall (PreH1 : (px >= (0 : Int))) (PreH2 : (qx >= (0 : Int))) (PreH3 : (px <= INT_MAX)) (PreH4 : (qx <= INT_MAX)) ,
  (store_pos_int_pair q qx qy)
  ** (store_pos_int_pair p px py)
  ** ((( &( "temp" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
|--
  “ ((px - qx) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (px - qx)) ”

noncomputable def diffx2_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (px : Int) (py : Int) (qx : Int) (qy : Int) (p : Int) (q : Int) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)
|--
  “ (px >= (0 : Int)) ” &&
  “ (qx >= (0 : Int)) ” &&
  “ (px <= INT_MAX) ” &&
  “ (qx <= INT_MAX) ”
  &&  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)

noncomputable def diffx2_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (px : Int) (py : Int) (qx : Int) (qy : Int) (p : Int) (q : Int) ,
forall (PreH1 : (px >= (0 : Int))) (PreH2 : (qx >= (0 : Int))) (PreH3 : (px <= INT_MAX)) (PreH4 : (qx <= INT_MAX)) ,
  (store_pos_int_pair q qx qy)
  ** (store_pos_int_pair p px py)
|--
  “ ((px - qx) = (px - qx)) ”
  &&  (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)

noncomputable def diffx2_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (px : Int) (py : Int) (qx : Int) (qy : Int) (p : Int) (q : Int) ,
forall (PreH1 : (px >= (0 : Int))) (PreH2 : (qx >= (0 : Int))) (PreH3 : (px <= INT_MAX)) (PreH4 : (qx <= INT_MAX)) ,
  (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)
|--
  “ (px >= (0 : Int)) ” &&
  “ (qx >= (0 : Int)) ” &&
  “ (px <= INT_MAX) ” &&
  “ (qx <= INT_MAX) ”
  &&  ((&(((p) # struct "int_pair") ->ₛ "a")) # Int |-> (px))
  ** (store_pos_int_pair_y_only p px py)
  ** (store_pos_int_pair q qx qy)

noncomputable def diffx2_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (px : Int) (py : Int) (qx : Int) (qy : Int) (p : Int) (q : Int) ,
forall (PreH1 : (px >= (0 : Int))) (PreH2 : (qx >= (0 : Int))) (PreH3 : (px <= INT_MAX)) (PreH4 : (qx <= INT_MAX)) ,
  (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)
|--
  “ (px >= (0 : Int)) ” &&
  “ (qx >= (0 : Int)) ” &&
  “ (px <= INT_MAX) ” &&
  “ (qx <= INT_MAX) ”
  &&  ((&(((q) # struct "int_pair") ->ₛ "a")) # Int |-> (qx))
  ** (store_pos_int_pair_y_only q qx qy)
  ** (store_pos_int_pair p px py)

noncomputable def getx_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
  (store_pos_int_pair p x y)
|--
  “ (x >= (0 : Int)) ”
  &&  (store_pos_int_pair p x y)

noncomputable def getx_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
  (store_pos_int_pair p x y)
|--
  ((&(((p) # struct "int_pair") ->ₛ "a")) # Int |-> (x))
  ** (store_pos_int_pair_y_only p x y)

noncomputable def slow_sub_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (x >= y)) (PreH2 : (x0 >= (0 : Int))) (PreH3 : (y0 >= (0 : Int))) (PreH4 : ((x - x0) = (y - y0))) (PreH5 : (x >= x0)) ,
  (store_pos_int_pair p x0 y0)
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def slow_sub_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p x0 y0)
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((x0 - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x0 - 1)) ”
) ∨
(
forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p x0 y0)
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((x0 - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x0 - 1)) ”
)

noncomputable def slow_sub_safety_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p x0 y0)
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((x0 - 1) <= INT_MAX) ”

noncomputable def slow_sub_safety_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p x0 y0)
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((INT_MIN) <= (x0 - 1)) ”

noncomputable def slow_sub_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p x0 y0)
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def slow_sub_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p (x0 - 1) y0)
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((y0 - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y0 - 1)) ”
) ∨
(
forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p (x0 - 1) y0)
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((y0 - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y0 - 1)) ”
)

noncomputable def slow_sub_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p (x0 - 1) y0)
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((y0 - 1) <= INT_MAX) ”

noncomputable def slow_sub_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p (x0 - 1) y0)
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((INT_MIN) <= (y0 - 1)) ”

noncomputable def slow_sub_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p (x0 - 1) y0)
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def slow_sub_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
forall (PreH1 : (x >= y)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** (store_pos_int_pair p x y)
|--
  EX x0 : Int, EX y0 : Int,
  “ (x >= y) ” &&
  “ (x0 >= (0 : Int)) ” &&
  “ (y0 >= (0 : Int)) ” &&
  “ ((x - x0) = (y - y0)) ” &&
  “ (x >= x0) ”
  &&  ((( &( "p" ) )) # Ptr |-> (p))
  ** (store_pos_int_pair p x0 y0)

noncomputable def slow_sub_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p (x0 - 1) (y0 - 1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  EX x0_2 : Int, EX y0_2 : Int,
  “ (x >= y) ” &&
  “ (x0_2 >= (0 : Int)) ” &&
  “ (y0_2 >= (0 : Int)) ” &&
  “ ((x - x0_2) = (y - y0_2)) ” &&
  “ (x >= x0_2) ”
  &&  ((( &( "p" ) )) # Ptr |-> (p))
  ** (store_pos_int_pair p x0_2 y0_2)

noncomputable def slow_sub_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 = (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p x0 y0)
|--
  (store_pos_int_pair p (x - y) (0 : Int))
) ∨
(
forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 = (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p x0 y0)
|--
  (store_pos_int_pair p (x - y) (0 : Int))
)

noncomputable def slow_sub_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 = (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p x0 y0)
|--
  (store_pos_int_pair p (x - y) (0 : Int))

noncomputable def slow_sub_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (x >= y)) (PreH2 : (x0 >= (0 : Int))) (PreH3 : (y0 >= (0 : Int))) (PreH4 : ((x - x0) = (y - y0))) (PreH5 : (x >= x0)) ,
  (store_pos_int_pair p x0 y0)
|--
  “ (x >= y) ” &&
  “ (x0 >= (0 : Int)) ” &&
  “ (y0 >= (0 : Int)) ” &&
  “ ((x - x0) = (y - y0)) ” &&
  “ (x >= x0) ”
  &&  ((&(((p) # struct "int_pair") ->ₛ "b")) # Int |-> (y0))
  ** (store_pos_int_pair_x_only p x0 y0)

noncomputable def slow_sub_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p x0 y0)
|--
  “ (y0 ≠ (0 : Int)) ” &&
  “ (x >= y) ” &&
  “ (x0 >= (0 : Int)) ” &&
  “ (y0 >= (0 : Int)) ” &&
  “ ((x - x0) = (y - y0)) ” &&
  “ (x >= x0) ”
  &&  ((&(((p) # struct "int_pair") ->ₛ "a")) # Int |-> (x0))
  ** (store_pos_int_pair_y_only p x0 y0)

noncomputable def slow_sub_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p x0 y0)
|--
  “ (y0 ≠ (0 : Int)) ” &&
  “ (x >= y) ” &&
  “ (x0 >= (0 : Int)) ” &&
  “ (y0 >= (0 : Int)) ” &&
  “ ((x - x0) = (y - y0)) ” &&
  “ (x >= x0) ”
  &&  ((&(((p) # struct "int_pair") ->ₛ "a")) # Int |->_)
  ** (store_pos_int_pair_y_only p x0 y0)

noncomputable def slow_sub_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p (x0 - 1) y0)
|--
  “ (y0 ≠ (0 : Int)) ” &&
  “ (x >= y) ” &&
  “ (x0 >= (0 : Int)) ” &&
  “ (y0 >= (0 : Int)) ” &&
  “ ((x - x0) = (y - y0)) ” &&
  “ (x >= x0) ”
  &&  ((&(((p) # struct "int_pair") ->ₛ "b")) # Int |-> (y0))
  ** (store_pos_int_pair_x_only p (x0 - 1) y0)

noncomputable def slow_sub_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) (x0 : Int) (y0 : Int) ,
forall (PreH1 : (y0 ≠ (0 : Int))) (PreH2 : (x >= y)) (PreH3 : (x0 >= (0 : Int))) (PreH4 : (y0 >= (0 : Int))) (PreH5 : ((x - x0) = (y - y0))) (PreH6 : (x >= x0)) ,
  (store_pos_int_pair p (x0 - 1) y0)
|--
  “ (y0 ≠ (0 : Int)) ” &&
  “ (x >= y) ” &&
  “ (x0 >= (0 : Int)) ” &&
  “ (y0 >= (0 : Int)) ” &&
  “ ((x - x0) = (y - y0)) ” &&
  “ (x >= x0) ”
  &&  ((&(((p) # struct "int_pair") ->ₛ "b")) # Int |->_)
  ** (store_pos_int_pair_x_only p (x0 - 1) y0)

noncomputable def swap_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** (store_pos_int_pair p x y)
|--
  “ (y >= (0 : Int)) ” &&
  “ (x >= (0 : Int)) ”
  &&  ((&(((p) # struct "int_pair") ->ₛ "b")) # Int |-> (y))
  ** ((&(((p) # struct "int_pair") ->ₛ "a")) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (p))

noncomputable def swap_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
forall (PreH1 : (y >= (0 : Int))) (PreH2 : (x >= (0 : Int))) ,
  ((( &( "temp" ) )) # Int |-> (x))
  ** ((&(((p) # struct "int_pair") ->ₛ "b")) # Int |-> (x))
  ** ((&(((p) # struct "int_pair") ->ₛ "a")) # Int |-> (y))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (y >= (0 : Int)) ” &&
  “ (x >= (0 : Int)) ”
  &&  (store_pos_int_pair p y x)
  ** ((( &( "temp" ) )) # Int |-> (x))
  ** ((( &( "p" ) )) # Ptr |-> (p))

noncomputable def swap_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
forall (PreH1 : (y >= (0 : Int))) (PreH2 : (x >= (0 : Int))) ,
  (store_pos_int_pair p y x)
|--
  (store_pos_int_pair p y x)

noncomputable def swap2_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** (store_pos_int_pair p x y)
|--
  “ (x >= (0 : Int)) ” &&
  “ (y >= (0 : Int)) ”
  &&  ((( &( "p" ) )) # Ptr |-> (p))
  ** (store_pos_int_pair p x y)

noncomputable def swap2_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : (y >= (0 : Int))) ,
  (store_pos_int_pair p y x)
|--
  (store_pos_int_pair p y x)

noncomputable def swap2_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : (y >= (0 : Int))) ,
  (store_pos_int_pair p x y)
|--
  “ (x >= (0 : Int)) ” &&
  “ (y >= (0 : Int)) ”
  &&  ((&(((p) # struct "int_pair") ->ₛ "a")) # Int |-> (x))
  ** (store_pos_int_pair_y_only p x y)

noncomputable def swap2_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : (y >= (0 : Int))) ,
  (store_pos_int_pair p x y)
|--
  “ (x >= (0 : Int)) ” &&
  “ (y >= (0 : Int)) ”
  &&  ((&(((p) # struct "int_pair") ->ₛ "b")) # Int |-> (y))
  ** (store_pos_int_pair_x_only p x y)

noncomputable def swap2_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : (y >= (0 : Int))) ,
  (store_pos_int_pair p x y)
|--
  “ (x >= (0 : Int)) ” &&
  “ (y >= (0 : Int)) ”
  &&  ((&(((p) # struct "int_pair") ->ₛ "a")) # Int |->_)
  ** (store_pos_int_pair_y_only p x y)

noncomputable def swap2_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) (p : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : (y >= (0 : Int))) ,
  (store_pos_int_pair p y y)
|--
  “ (x >= (0 : Int)) ” &&
  “ (y >= (0 : Int)) ”
  &&  ((&(((p) # struct "int_pair") ->ₛ "b")) # Int |->_)
  ** (store_pos_int_pair_x_only p y y)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_diffx1_safety_wit_1 : diffx1_safety_wit_1 (programVariables := programVariables)
  proof_of_diffx1_entail_wit_1 : diffx1_entail_wit_1 (programVariables := programVariables)
  proof_of_diffx1_return_wit_1 : diffx1_return_wit_1 (programVariables := programVariables)
  proof_of_diffx1_partial_solve_wit_1 : diffx1_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_diffx1_partial_solve_wit_2 : diffx1_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_diffx2_safety_wit_1 : diffx2_safety_wit_1 (programVariables := programVariables)
  proof_of_diffx2_entail_wit_1 : diffx2_entail_wit_1 (programVariables := programVariables)
  proof_of_diffx2_return_wit_1 : diffx2_return_wit_1 (programVariables := programVariables)
  proof_of_diffx2_partial_solve_wit_1 : diffx2_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_diffx2_partial_solve_wit_2 : diffx2_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_getx_return_wit_1 : getx_return_wit_1 (programVariables := programVariables)
  proof_of_getx_partial_solve_wit_1 : getx_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_slow_sub_safety_wit_1 : slow_sub_safety_wit_1 (programVariables := programVariables)
  proof_of_slow_sub_safety_wit_3 : slow_sub_safety_wit_3 (programVariables := programVariables)
  proof_of_slow_sub_safety_wit_5 : slow_sub_safety_wit_5 (programVariables := programVariables)
  proof_of_slow_sub_entail_wit_1 : slow_sub_entail_wit_1 (programVariables := programVariables)
  proof_of_slow_sub_entail_wit_2 : slow_sub_entail_wit_2 (programVariables := programVariables)
  proof_of_slow_sub_partial_solve_wit_1 : slow_sub_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_slow_sub_partial_solve_wit_2 : slow_sub_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_slow_sub_partial_solve_wit_3 : slow_sub_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_slow_sub_partial_solve_wit_4 : slow_sub_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_slow_sub_partial_solve_wit_5 : slow_sub_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_swap_entail_wit_1 : swap_entail_wit_1 (programVariables := programVariables)
  proof_of_swap_entail_wit_2 : swap_entail_wit_2 (programVariables := programVariables)
  proof_of_swap_return_wit_1 : swap_return_wit_1 (programVariables := programVariables)
  proof_of_swap2_entail_wit_1 : swap2_entail_wit_1 (programVariables := programVariables)
  proof_of_swap2_return_wit_1 : swap2_return_wit_1 (programVariables := programVariables)
  proof_of_swap2_partial_solve_wit_1 : swap2_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_swap2_partial_solve_wit_2 : swap2_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_swap2_partial_solve_wit_3 : swap2_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_swap2_partial_solve_wit_4 : swap2_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_slow_sub_safety_wit_2 : slow_sub_safety_wit_2 (programVariables := programVariables)
  proof_of_slow_sub_safety_wit_4 : slow_sub_safety_wit_4 (programVariables := programVariables)
  proof_of_slow_sub_return_wit_1 : slow_sub_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal
