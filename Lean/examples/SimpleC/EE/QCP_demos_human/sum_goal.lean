import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_human.sum_c_program
import SimpleC.EE.QCP_demos_human.sum_c_program_spec

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.sum_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_human.sum_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance sum_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def arr_sum_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def arr_sum_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
)

noncomputable def arr_sum_safety_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ”

noncomputable def arr_sum_safety_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”

noncomputable def arr_sum_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def arr_sum_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ”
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

noncomputable def arr_sum_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))))

noncomputable def arr_sum_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l)))))

noncomputable def arr_sum_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ (ret = (sum (l))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
)

noncomputable def arr_sum_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (ret = (sum (l)))

noncomputable def arr_sum_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)

noncomputable def arr_sum_do_while_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_do_while_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def arr_sum_do_while_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def arr_sum_do_while_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def arr_sum_do_while_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def arr_sum_do_while_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def arr_sum_do_while_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_do_while_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
)

noncomputable def arr_sum_do_while_safety_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ”

noncomputable def arr_sum_do_while_safety_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”

noncomputable def arr_sum_do_while_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_do_while_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l)))))

noncomputable def arr_sum_do_while_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= n) ” &&
  “ (((0 : Int) + (Znth (0 : Int) l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ”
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

noncomputable def arr_sum_do_while_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (((0 : Int) + (Znth (0 : Int) l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) (((0 : Int) + 1)) (l)))))

noncomputable def arr_sum_do_while_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i = n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ (ret = (sum (l))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i = n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
)

noncomputable def arr_sum_do_while_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i = n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (ret = (sum (l)))

noncomputable def arr_sum_do_while_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ”
  &&  (((a + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** (intArray.missing_i a (0 : Int) (0 : Int) n l)

noncomputable def arr_sum_do_while_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ (i ≠ n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)

noncomputable def arr_sum_for_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def arr_sum_for_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def arr_sum_for_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
)

noncomputable def arr_sum_for_safety_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ”

noncomputable def arr_sum_for_safety_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”

noncomputable def arr_sum_for_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def arr_sum_for_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_for_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ”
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

noncomputable def arr_sum_for_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))))

noncomputable def arr_sum_for_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_for_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l)))))

noncomputable def arr_sum_for_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ (ret = (sum (l))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
)

noncomputable def arr_sum_for_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (ret = (sum (l)))

noncomputable def arr_sum_for_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)

noncomputable def arr_sum_which_implies_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def arr_sum_which_implies_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def arr_sum_which_implies_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
)

noncomputable def arr_sum_which_implies_safety_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ”

noncomputable def arr_sum_which_implies_safety_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”

noncomputable def arr_sum_which_implies_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH7 : ((0 : Int) < n)) (PreH8 : (n < 100)) (PreH9 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def arr_sum_which_implies_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH7 : ((0 : Int) < n)) (PreH8 : (n < 100)) (PreH9 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_which_implies_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ”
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

noncomputable def arr_sum_which_implies_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))))

noncomputable def arr_sum_which_implies_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH7 : ((0 : Int) < n)) (PreH8 : (n < 100)) (PreH9 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH7 : ((0 : Int) < n)) (PreH8 : (n < 100)) (PreH9 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_which_implies_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : (i < n)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH7 : ((0 : Int) < n)) (PreH8 : (n < 100)) (PreH9 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l)))))

noncomputable def arr_sum_which_implies_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ (ret = (sum (l))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
)

noncomputable def arr_sum_which_implies_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (ret = (sum (l)))

noncomputable def arr_sum_which_implies_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (intArray.full a n l)

noncomputable def arr_sum_which_implies_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)

noncomputable def arr_sum_which_implies_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)

noncomputable def arr_sum_which_implies_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) ,
  (intArray.full a n l)
|--
  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)

noncomputable def arr_sum_which_implies_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (i : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) ,
  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (a : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) <= INT_MAX)) (PreH2 : ((Znth i l (0 : Int)) >= INT_MIN)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) ,
  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)
|--
  (intArray.full a n l)
)

noncomputable def arr_sum_which_implies_which_implies_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (a : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) <= INT_MAX)) (PreH2 : ((Znth i l (0 : Int)) >= INT_MIN)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i < n)) ,
  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)
|--
  (intArray.full a n l)

noncomputable def arr_sum_update_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def arr_sum_update_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def arr_sum_update_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((ret + (Znth i ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))) (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((ret + (Znth i ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))) (0 : Int)))) ”
)

noncomputable def arr_sum_update_safety_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((ret + (Znth i ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))) (0 : Int))) <= INT_MAX) ”

noncomputable def arr_sum_update_safety_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((INT_MIN) <= (ret + (Znth i ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))) (0 : Int)))) ”

noncomputable def arr_sum_update_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))) (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_update_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((0 : Int)) (((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))) (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def arr_sum_update_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((0 : Int)) (((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))) (0 : Int)))))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_update_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ”
  &&  (intArray.full a n ((zeros ((0 : Int))) ++ ((@sublist Int) ((0 : Int)) (n) (l))))
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ (l = ((zeros ((0 : Int))) ++ ((@sublist Int) ((0 : Int)) (n) (l)))) ”
  &&  emp
)

noncomputable def arr_sum_update_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))))

noncomputable def arr_sum_update_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (n = ((@Zlength Int) (l)))

noncomputable def arr_sum_update_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (l = ((zeros ((0 : Int))) ++ ((@sublist Int) ((0 : Int)) (n) (l))))

noncomputable def arr_sum_update_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((0 : Int)) (((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))))))
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ ((ret + (Znth i ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))) (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (intArray.full a n ((zeros ((i + 1))) ++ ((@sublist Int) ((i + 1)) (n) (l))))
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ ((ret + (Znth i ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))) (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ” &&
  “ (((@replace_Znth Int) (i) ((0 : Int)) (((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))))) = ((zeros ((i + 1))) ++ ((@sublist Int) ((i + 1)) (n) (l)))) ”
  &&  emp
)

noncomputable def arr_sum_update_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  ((ret + (Znth i ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))) (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l)))))

noncomputable def arr_sum_update_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (((@replace_Znth Int) (i) ((0 : Int)) (((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))))) = ((zeros ((i + 1))) ++ ((@sublist Int) ((i + 1)) (n) (l))))

noncomputable def arr_sum_update_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n ((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))
|--
  “ (ret = (sum (l))) ”
  &&  (intArray.full a n (zeros (n)))
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ (ret = (sum (l))) ” &&
  “ (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))) = (zeros (n))) ”
  &&  emp
)

noncomputable def arr_sum_update_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (ret = (sum (l)))

noncomputable def arr_sum_update_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))) = (zeros (n)))

noncomputable def arr_sum_update_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n ((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (intArray.full a n ((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))

noncomputable def arr_sum_update_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))))
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))) (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))))

noncomputable def arr_sum_update_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Int) (l)))) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))))
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (n = ((@Zlength Int) (l))) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a i (0 : Int) n ((@replace_Znth Int) (i) ((Znth i l (0 : Int))) (((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))))

noncomputable def arr_sum_update_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (l)))) ,
  (intArray.full a n ((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))
|--
  (intArray.missing_i a i (0 : Int) n ((zeros (i)) ++ ((@sublist Int) (i) (n) (l))))
  ** (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (l)))) ,
  TT && emp 
|--
  “ ((Znth i l (0 : Int)) = (Znth i ((zeros (i)) ++ ((@sublist Int) (i) (n) (l))) (0 : Int))) ”
  &&  emp
)

noncomputable def arr_sum_update_which_implies_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (l)))) ,
  ((Znth i l (0 : Int)) = (Znth i ((zeros (i)) ++ ((@sublist Int) (i) (n) (l))) (0 : Int)))

noncomputable def arr_sum_pointer_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_pointer_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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

noncomputable def arr_sum_pointer_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i <= n)) (PreH3 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH4 : ((0 : Int) < n)) (PreH5 : (n < 100)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "endp" ) )) # Ptr |-> ((a + (n * sizeof(INT)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_pointer_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "endp" ) )) # Ptr |-> ((a + (n * sizeof(INT)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "endp" ) )) # Ptr |-> ((a + (n * sizeof(INT)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”
)

noncomputable def arr_sum_pointer_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "endp" ) )) # Ptr |-> ((a + (n * sizeof(INT)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((ret + (Znth i l (0 : Int))) <= INT_MAX) ”

noncomputable def arr_sum_pointer_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> (ret))
  ** ((( &( "endp" ) )) # Ptr |-> ((a + (n * sizeof(INT)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((INT_MIN) <= (ret + (Znth i l (0 : Int)))) ”

noncomputable def arr_sum_pointer_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
  ** ((( &( "endp" ) )) # Ptr |-> ((a + (n * sizeof(INT)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def arr_sum_pointer_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # Int |-> ((ret + (Znth i l (0 : Int)))))
  ** ((( &( "endp" ) )) # Ptr |-> ((a + (n * sizeof(INT)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_pointer_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ”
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

noncomputable def arr_sum_pointer_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))))

noncomputable def arr_sum_pointer_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ (i ≠ n) ” &&
  “ ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ (i ≠ n) ”
  &&  emp
)

noncomputable def arr_sum_pointer_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (i ≠ n)

noncomputable def arr_sum_pointer_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_pointer_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  ((ret + (Znth i l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l)))))

noncomputable def arr_sum_pointer_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) = (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ (ret = (sum (l))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) = (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
)

noncomputable def arr_sum_pointer_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) = (0 : Int))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH5 : ((0 : Int) < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (ret = (sum (l)))

noncomputable def arr_sum_pointer_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_human.sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) ,
  (intArray.full a n l)
|--
  “ (i ≠ n) ” &&
  “ ((Z.quot ((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) sizeof(INT)) ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < 100) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_arr_sum_safety_wit_1 : arr_sum_safety_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_safety_wit_2 : arr_sum_safety_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_safety_wit_4 : arr_sum_safety_wit_4 (programVariables := programVariables)
  proof_of_arr_sum_safety_wit_5 : arr_sum_safety_wit_5 (programVariables := programVariables)
  proof_of_arr_sum_partial_solve_wit_1 : arr_sum_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_do_while_safety_wit_1 : arr_sum_do_while_safety_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_do_while_safety_wit_2 : arr_sum_do_while_safety_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_do_while_safety_wit_3 : arr_sum_do_while_safety_wit_3 (programVariables := programVariables)
  proof_of_arr_sum_do_while_safety_wit_4 : arr_sum_do_while_safety_wit_4 (programVariables := programVariables)
  proof_of_arr_sum_do_while_safety_wit_5 : arr_sum_do_while_safety_wit_5 (programVariables := programVariables)
  proof_of_arr_sum_do_while_safety_wit_6 : arr_sum_do_while_safety_wit_6 (programVariables := programVariables)
  proof_of_arr_sum_do_while_safety_wit_7 : arr_sum_do_while_safety_wit_7 (programVariables := programVariables)
  proof_of_arr_sum_do_while_partial_solve_wit_1 : arr_sum_do_while_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_do_while_partial_solve_wit_2 : arr_sum_do_while_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_for_safety_wit_1 : arr_sum_for_safety_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_for_safety_wit_2 : arr_sum_for_safety_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_for_safety_wit_4 : arr_sum_for_safety_wit_4 (programVariables := programVariables)
  proof_of_arr_sum_for_safety_wit_5 : arr_sum_for_safety_wit_5 (programVariables := programVariables)
  proof_of_arr_sum_for_partial_solve_wit_1 : arr_sum_for_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_which_implies_safety_wit_1 : arr_sum_which_implies_safety_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_which_implies_safety_wit_2 : arr_sum_which_implies_safety_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_which_implies_safety_wit_4 : arr_sum_which_implies_safety_wit_4 (programVariables := programVariables)
  proof_of_arr_sum_which_implies_safety_wit_5 : arr_sum_which_implies_safety_wit_5 (programVariables := programVariables)
  proof_of_arr_sum_which_implies_partial_solve_wit_1 : arr_sum_which_implies_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_which_implies_partial_solve_wit_2 : arr_sum_which_implies_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_which_implies_partial_solve_wit_3 : arr_sum_which_implies_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_arr_sum_which_implies_which_implies_wit_1 : arr_sum_which_implies_which_implies_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_update_safety_wit_1 : arr_sum_update_safety_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_update_safety_wit_2 : arr_sum_update_safety_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_update_safety_wit_4 : arr_sum_update_safety_wit_4 (programVariables := programVariables)
  proof_of_arr_sum_update_safety_wit_5 : arr_sum_update_safety_wit_5 (programVariables := programVariables)
  proof_of_arr_sum_update_safety_wit_6 : arr_sum_update_safety_wit_6 (programVariables := programVariables)
  proof_of_arr_sum_update_partial_solve_wit_1 : arr_sum_update_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_update_partial_solve_wit_2 : arr_sum_update_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_update_partial_solve_wit_3 : arr_sum_update_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_arr_sum_pointer_safety_wit_1 : arr_sum_pointer_safety_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_pointer_safety_wit_2 : arr_sum_pointer_safety_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_pointer_safety_wit_3 : arr_sum_pointer_safety_wit_3 (programVariables := programVariables)
  proof_of_arr_sum_pointer_safety_wit_5 : arr_sum_pointer_safety_wit_5 (programVariables := programVariables)
  proof_of_arr_sum_pointer_safety_wit_6 : arr_sum_pointer_safety_wit_6 (programVariables := programVariables)
  proof_of_arr_sum_pointer_partial_solve_wit_1 : arr_sum_pointer_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_safety_wit_3 : arr_sum_safety_wit_3 (programVariables := programVariables)
  proof_of_arr_sum_entail_wit_1 : arr_sum_entail_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_entail_wit_2 : arr_sum_entail_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_return_wit_1 : arr_sum_return_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_do_while_safety_wit_8 : arr_sum_do_while_safety_wit_8 (programVariables := programVariables)
  proof_of_arr_sum_do_while_entail_wit_1 : arr_sum_do_while_entail_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_do_while_entail_wit_2 : arr_sum_do_while_entail_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_do_while_return_wit_1 : arr_sum_do_while_return_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_for_safety_wit_3 : arr_sum_for_safety_wit_3 (programVariables := programVariables)
  proof_of_arr_sum_for_entail_wit_1 : arr_sum_for_entail_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_for_entail_wit_2 : arr_sum_for_entail_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_for_return_wit_1 : arr_sum_for_return_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_which_implies_safety_wit_3 : arr_sum_which_implies_safety_wit_3 (programVariables := programVariables)
  proof_of_arr_sum_which_implies_entail_wit_1 : arr_sum_which_implies_entail_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_which_implies_entail_wit_2 : arr_sum_which_implies_entail_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_which_implies_return_wit_1 : arr_sum_which_implies_return_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_which_implies_which_implies_wit_2 : arr_sum_which_implies_which_implies_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_update_safety_wit_3 : arr_sum_update_safety_wit_3 (programVariables := programVariables)
  proof_of_arr_sum_update_entail_wit_1 : arr_sum_update_entail_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_update_entail_wit_2 : arr_sum_update_entail_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_update_return_wit_1 : arr_sum_update_return_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_update_which_implies_wit_1 : arr_sum_update_which_implies_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_pointer_safety_wit_4 : arr_sum_pointer_safety_wit_4 (programVariables := programVariables)
  proof_of_arr_sum_pointer_entail_wit_1 : arr_sum_pointer_entail_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_pointer_entail_wit_2 : arr_sum_pointer_entail_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_pointer_entail_wit_3 : arr_sum_pointer_entail_wit_3 (programVariables := programVariables)
  proof_of_arr_sum_pointer_return_wit_1 : arr_sum_pointer_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_human.sum_goal
