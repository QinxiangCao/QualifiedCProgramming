import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program
import SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program_spec
import SimpleC.EE.QCP_demos_LLM.generated.sll_def_h_program
import SimpleC.EE.QCP_demos_LLM.sll_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program
open SimpleC.EE.QCP_demos_LLM.generated.sll_def_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance array_cases_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "ret" ) )) # UInt |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (uintArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((( &( "ret" ) )) # UInt |-> ((0 : Int)))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (uintArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def arr_sum_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (uintArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # UInt |-> ((unsigned_last_nbits ((ret + (Znth i l (0 : Int)))) (32))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def arr_sum_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (uintArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ret" ) )) # UInt |-> ((unsigned_last_nbits ((ret + (Znth i l (0 : Int)))) (32))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def arr_sum_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  (uintArray.full a n l)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100))) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ”
  &&  (uintArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l (0 : Int))) ∧ ((Znth i l (0 : Int)) < 100)))) ,
  ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))))

noncomputable def arr_sum_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (uintArray.full a n l)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ ((unsigned_last_nbits ((ret + (Znth i l (0 : Int)))) (32)) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  (uintArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ ((unsigned_last_nbits ((ret + (Znth i l (0 : Int)))) (32)) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l))))) ”
  &&  emp
)

noncomputable def arr_sum_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  ((unsigned_last_nbits ((ret + (Znth i l (0 : Int)))) (32)) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (l)))))

noncomputable def arr_sum_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (uintArray.full a n l)
|--
  “ (ret = (sum (l))) ”
  &&  (uintArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
)

noncomputable def arr_sum_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (ret = (sum (l)))

noncomputable def arr_sum_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (a : Int) (i : Int) (ret : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < 100)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100)))) (PreH7 : (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l)))))) ,
  (uintArray.full a n l)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> (((0 : Int) <= (Znth i_2 l (0 : Int))) ∧ ((Znth i_2 l (0 : Int)) < 100))) ” &&
  “ (ret = (sum (((@sublist Int) ((0 : Int)) (i) (l))))) ”
  &&  (((a + (i * sizeof(UINT)))) # UInt |-> ((Znth i l (0 : Int))))
  ** (uintArray.missing_i a i (0 : Int) n l)

noncomputable def array_copy1_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.undef_full dest n)
  ** (intArray.full src n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_copy1_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg dest (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (l)) ++ ((Znth i l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg dest (i + 1) n)
  ** (intArray.full src n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_copy1_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg dest (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (l)) ++ ((Znth i l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg dest (i + 1) n)
  ** (intArray.full src n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_copy1_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  (intArray.undef_full dest n)
  ** (intArray.full src n l)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.seg dest (0 : Int) (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))
  ** (intArray.undef_seg dest (0 : Int) n)
  ** (intArray.full src n l)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def array_copy1_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)) = (@List.nil Int))

noncomputable def array_copy1_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg dest (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (l)) ++ ((Znth i l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg dest (i + 1) n)
  ** (intArray.full src n l)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.seg dest (0 : Int) (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (l)))
  ** (intArray.undef_seg dest (i + 1) n)
  ** (intArray.full src n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (i) (l)) ++ ((Znth i l (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (l))) ”
  &&  emp
)

noncomputable def array_copy1_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  ((((@sublist Int) ((0 : Int)) (i) (l)) ++ ((Znth i l (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (l)))

noncomputable def array_copy1_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg dest (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))
  ** (intArray.undef_seg dest i n)
  ** (intArray.full src n l)
|--
  (intArray.full dest n l)
  ** (intArray.full src n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) (i) (l)) = l) ”
  &&  emp
)

noncomputable def array_copy1_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (((@sublist Int) ((0 : Int)) (i) (l)) = l)

noncomputable def array_copy1_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.seg dest (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))
  ** (intArray.undef_seg dest i n)
  ** (intArray.full src n l)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((src + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i src i (0 : Int) n l)
  ** (intArray.seg dest (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))
  ** (intArray.undef_seg dest i n)

noncomputable def array_copy1_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (intArray.full src n l)
  ** (intArray.seg dest (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))
  ** (intArray.undef_seg dest i n)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((dest + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg dest (i + 1) n)
  ** (intArray.full src n l)
  ** (intArray.seg dest (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))

noncomputable def array_concat_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= m)) (PreH3 : ((n + m) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full a n l1)
  ** (intArray.full b m l2)
  ** (intArray.undef_full ret (n + m))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_concat_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg ret (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((Znth i l1 (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ret (i + 1) (n + m))
  ** (intArray.full a n l1)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full b m l2)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_concat_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg ret (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((Znth i l1 (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ret (i + 1) (n + m))
  ** (intArray.full a n l1)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full b m l2)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_concat_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.seg ret (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l1)))
  ** (intArray.undef_seg ret i (n + m))
  ** (intArray.full a n l1)
  ** (intArray.full b m l2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_concat_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.seg ret (0 : Int) (n + i) (l1 ++ ((@sublist Int) ((0 : Int)) (i) (l2))))
  ** (intArray.undef_seg ret (n + i) (n + m))
  ** (intArray.full a n l1)
  ** (intArray.full b m l2)
|--
  “ ((n + i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + i)) ”

noncomputable def array_concat_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg ret (0 : Int) ((n + i) + 1) ((l1 ++ ((@sublist Int) ((0 : Int)) (i) (l2))) ++ ((Znth i l2 (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ret ((n + i) + 1) (n + m))
  ** (intArray.full b m l2)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full a n l1)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_concat_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg ret (0 : Int) ((n + i) + 1) ((l1 ++ ((@sublist Int) ((0 : Int)) (i) (l2))) ++ ((Znth i l2 (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ret ((n + i) + 1) (n + m))
  ** (intArray.full b m l2)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full a n l1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_concat_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= m)) (PreH3 : ((n + m) < INT_MAX)) ,
  (intArray.full a n l1)
  ** (intArray.full b m l2)
  ** (intArray.undef_full ret (n + m))
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (intArray.seg ret (0 : Int) (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (l1)))
  ** (intArray.undef_seg ret (0 : Int) (n + m))
  ** (intArray.full a n l1)
  ** (intArray.full b m l2)
) ∨
(
forall (l1 : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= m)) (PreH3 : ((n + m) < INT_MAX)) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (l1)) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def array_concat_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= m)) (PreH3 : ((n + m) < INT_MAX)) ,
  (((@sublist Int) ((0 : Int)) ((0 : Int)) (l1)) = (@List.nil Int))

noncomputable def array_concat_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg ret (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((Znth i l1 (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ret (i + 1) (n + m))
  ** (intArray.full a n l1)
  ** (intArray.full b m l2)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (intArray.seg ret (0 : Int) (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (l1)))
  ** (intArray.undef_seg ret (i + 1) (n + m))
  ** (intArray.full a n l1)
  ** (intArray.full b m l2)
) ∨
(
forall (l1 : (List Int)) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((Znth i l1 (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (l1))) ”
  &&  emp
)

noncomputable def array_concat_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  ((((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((Znth i l1 (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (l1)))

noncomputable def array_concat_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg ret (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l1)))
  ** (intArray.undef_seg ret i (n + m))
  ** (intArray.full a n l1)
  ** (intArray.full b m l2)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (intArray.seg ret (0 : Int) (n + (0 : Int)) (l1 ++ ((@sublist Int) ((0 : Int)) ((0 : Int)) (l2))))
  ** (intArray.undef_seg ret (n + (0 : Int)) (n + m))
  ** (intArray.full a n l1)
  ** (intArray.full b m l2)
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg ret (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l1)))
|--
  (intArray.seg ret (0 : Int) (n + (0 : Int)) (l1 ++ ((@sublist Int) ((0 : Int)) ((0 : Int)) (l2))))
)

noncomputable def array_concat_entail_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg ret (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l1)))
|--
  (intArray.seg ret (0 : Int) (n + (0 : Int)) (l1 ++ ((@sublist Int) ((0 : Int)) ((0 : Int)) (l2))))

noncomputable def array_concat_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg ret (0 : Int) ((n + i) + 1) ((l1 ++ ((@sublist Int) ((0 : Int)) (i) (l2))) ++ ((Znth i l2 (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ret ((n + i) + 1) (n + m))
  ** (intArray.full b m l2)
  ** (intArray.full a n l1)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (intArray.seg ret (0 : Int) (n + (i + 1)) (l1 ++ ((@sublist Int) ((0 : Int)) ((i + 1)) (l2))))
  ** (intArray.undef_seg ret (n + (i + 1)) (n + m))
  ** (intArray.full a n l1)
  ** (intArray.full b m l2)
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg ret (0 : Int) ((n + i) + 1) ((l1 ++ ((@sublist Int) ((0 : Int)) (i) (l2))) ++ ((Znth i l2 (0 : Int)) :: (@List.nil Int))))
|--
  (intArray.seg ret (0 : Int) (n + (i + 1)) (l1 ++ ((@sublist Int) ((0 : Int)) ((i + 1)) (l2))))
)

noncomputable def array_concat_entail_wit_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg ret (0 : Int) ((n + i) + 1) ((l1 ++ ((@sublist Int) ((0 : Int)) (i) (l2))) ++ ((Znth i l2 (0 : Int)) :: (@List.nil Int))))
|--
  (intArray.seg ret (0 : Int) (n + (i + 1)) (l1 ++ ((@sublist Int) ((0 : Int)) ((i + 1)) (l2))))

noncomputable def array_concat_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg ret (0 : Int) (n + i) (l1 ++ ((@sublist Int) ((0 : Int)) (i) (l2))))
  ** (intArray.undef_seg ret (n + i) (n + m))
  ** (intArray.full a n l1)
  ** (intArray.full b m l2)
|--
  (intArray.full a n l1)
  ** (intArray.full b m l2)
  ** (intArray.full ret (n + m) (l1 ++ l2))
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  TT && emp 
|--
  “ ((l1 ++ ((@sublist Int) ((0 : Int)) (i) (l2))) = (l1 ++ l2)) ”
  &&  emp
)

noncomputable def array_concat_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  ((l1 ++ ((@sublist Int) ((0 : Int)) (i) (l2))) = (l1 ++ l2))

noncomputable def array_concat_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg ret (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l1)))
  ** (intArray.undef_seg ret i (n + m))
  ** (intArray.full a n l1)
  ** (intArray.full b m l2)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l1 (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l1)
  ** (intArray.seg ret (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l1)))
  ** (intArray.undef_seg ret i (n + m))
  ** (intArray.full b m l2)

noncomputable def array_concat_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.full a n l1)
  ** (intArray.seg ret (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l1)))
  ** (intArray.undef_seg ret i (n + m))
  ** (intArray.full b m l2)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (((ret + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ret (i + 1) (n + m))
  ** (intArray.full a n l1)
  ** (intArray.seg ret (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l1)))
  ** (intArray.full b m l2)

noncomputable def array_concat_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.seg ret (0 : Int) (n + i) (l1 ++ ((@sublist Int) ((0 : Int)) (i) (l2))))
  ** (intArray.undef_seg ret (n + i) (n + m))
  ** (intArray.full a n l1)
  ** (intArray.full b m l2)
|--
  “ (i < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (((b + (i * sizeof(INT)))) # Int |-> ((Znth i l2 (0 : Int))))
  ** (intArray.missing_i b i (0 : Int) m l2)
  ** (intArray.seg ret (0 : Int) (n + i) (l1 ++ ((@sublist Int) ((0 : Int)) (i) (l2))))
  ** (intArray.undef_seg ret (n + i) (n + m))
  ** (intArray.full a n l1)

noncomputable def array_concat_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (n : Int) (b : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= m)) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : ((n + m) < INT_MAX)) ,
  (intArray.full b m l2)
  ** (intArray.seg ret (0 : Int) (n + i) (l1 ++ ((@sublist Int) ((0 : Int)) (i) (l2))))
  ** (intArray.undef_seg ret (n + i) (n + m))
  ** (intArray.full a n l1)
|--
  “ (i < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((n + m) < INT_MAX) ”
  &&  (((ret + ((n + i) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ret ((n + i) + 1) (n + m))
  ** (intArray.full b m l2)
  ** (intArray.seg ret (0 : Int) (n + i) (l1 ++ ((@sublist Int) ((0 : Int)) (i) (l2))))
  ** (intArray.full a n l1)

noncomputable def array_swap_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (((@Zlength Int) (l1)) = n)) (PreH4 : (((@Zlength Int) (l2)) = n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n l1)
  ** (intArray.full b n l2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_swap_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : (((@Zlength Int) (l2)) = n)) ,
  (intArray.full b n ((@replace_Znth Int) (i) ((Znth i (((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))) (0 : Int))) ((((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))))))
  ** (intArray.full a n ((@replace_Znth Int) (i) ((Znth i (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))) (0 : Int))) ((((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_swap_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : (((@Zlength Int) (l2)) = n)) ,
  (intArray.full b n ((@replace_Znth Int) (i) ((Znth i (((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))) (0 : Int))) ((((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))))))
  ** (intArray.full a n ((@replace_Znth Int) (i) ((Znth i (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))) (0 : Int))) ((((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_swap_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (((@Zlength Int) (l1)) = n)) (PreH4 : (((@Zlength Int) (l2)) = n)) ,
  (intArray.full a n l1)
  ** (intArray.full b n l2)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((@Zlength Int) (l1)) = n) ” &&
  “ (((@Zlength Int) (l2)) = n) ”
  &&  (intArray.full a n (((@sublist Int) ((0 : Int)) ((0 : Int)) (l2)) ++ ((@sublist Int) ((0 : Int)) (n) (l1))))
  ** (intArray.full b n (((@sublist Int) ((0 : Int)) ((0 : Int)) (l1)) ++ ((@sublist Int) ((0 : Int)) (n) (l2))))
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (((@Zlength Int) (l1)) = n)) (PreH4 : (((@Zlength Int) (l2)) = n)) ,
  TT && emp 
|--
  “ (l1 = (((@sublist Int) ((0 : Int)) ((0 : Int)) (l2)) ++ ((@sublist Int) ((0 : Int)) (n) (l1)))) ” &&
  “ (l2 = (((@sublist Int) ((0 : Int)) ((0 : Int)) (l1)) ++ ((@sublist Int) ((0 : Int)) (n) (l2)))) ”
  &&  emp
)

noncomputable def array_swap_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (((@Zlength Int) (l1)) = n)) (PreH4 : (((@Zlength Int) (l2)) = n)) ,
  (l1 = (((@sublist Int) ((0 : Int)) ((0 : Int)) (l2)) ++ ((@sublist Int) ((0 : Int)) (n) (l1))))

noncomputable def array_swap_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (((@Zlength Int) (l1)) = n)) (PreH4 : (((@Zlength Int) (l2)) = n)) ,
  (l2 = (((@sublist Int) ((0 : Int)) ((0 : Int)) (l1)) ++ ((@sublist Int) ((0 : Int)) (n) (l2))))

noncomputable def array_swap_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : (((@Zlength Int) (l2)) = n)) ,
  (intArray.full b n ((@replace_Znth Int) (i) ((Znth i (((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))) (0 : Int))) ((((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))))))
  ** (intArray.full a n ((@replace_Znth Int) (i) ((Znth i (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))) (0 : Int))) ((((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))))))
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((@Zlength Int) (l1)) = n) ” &&
  “ (((@Zlength Int) (l2)) = n) ”
  &&  (intArray.full a n (((@sublist Int) ((0 : Int)) ((i + 1)) (l2)) ++ ((@sublist Int) ((i + 1)) (n) (l1))))
  ** (intArray.full b n (((@sublist Int) ((0 : Int)) ((i + 1)) (l1)) ++ ((@sublist Int) ((i + 1)) (n) (l2))))
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : (((@Zlength Int) (l2)) = n)) ,
  TT && emp 
|--
  “ (((@replace_Znth Int) (i) ((Znth i (((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))) (0 : Int))) ((((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))))) = (((@sublist Int) ((0 : Int)) ((i + 1)) (l1)) ++ ((@sublist Int) ((i + 1)) (n) (l2)))) ” &&
  “ (((@replace_Znth Int) (i) ((Znth i (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))) (0 : Int))) ((((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))))) = (((@sublist Int) ((0 : Int)) ((i + 1)) (l2)) ++ ((@sublist Int) ((i + 1)) (n) (l1)))) ”
  &&  emp
)

noncomputable def array_swap_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : (((@Zlength Int) (l2)) = n)) ,
  (((@replace_Znth Int) (i) ((Znth i (((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))) (0 : Int))) ((((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))))) = (((@sublist Int) ((0 : Int)) ((i + 1)) (l1)) ++ ((@sublist Int) ((i + 1)) (n) (l2))))

noncomputable def array_swap_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : (((@Zlength Int) (l2)) = n)) ,
  (((@replace_Znth Int) (i) ((Znth i (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))) (0 : Int))) ((((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))))) = (((@sublist Int) ((0 : Int)) ((i + 1)) (l2)) ++ ((@sublist Int) ((i + 1)) (n) (l1))))

noncomputable def array_swap_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : (((@Zlength Int) (l2)) = n)) ,
  (intArray.full a n (((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))))
  ** (intArray.full b n (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))))
|--
  (intArray.full a n l2)
  ** (intArray.full b n l1)
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : (((@Zlength Int) (l2)) = n)) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))) = l2) ” &&
  “ ((((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))) = l1) ”
  &&  emp
)

noncomputable def array_swap_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : (((@Zlength Int) (l2)) = n)) ,
  ((((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))) = l2)

noncomputable def array_swap_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : (((@Zlength Int) (l2)) = n)) ,
  ((((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))) = l1)

noncomputable def array_swap_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : (((@Zlength Int) (l2)) = n)) ,
  (intArray.full a n (((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))))
  ** (intArray.full b n (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))))
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((@Zlength Int) (l1)) = n) ” &&
  “ (((@Zlength Int) (l2)) = n) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i (((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))) (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n (((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))))
  ** (intArray.full b n (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))))

noncomputable def array_swap_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : (((@Zlength Int) (l2)) = n)) ,
  (intArray.full a n (((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))))
  ** (intArray.full b n (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))))
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((@Zlength Int) (l1)) = n) ” &&
  “ (((@Zlength Int) (l2)) = n) ”
  &&  (((b + (i * sizeof(INT)))) # Int |-> ((Znth i (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))) (0 : Int))))
  ** (intArray.missing_i b i (0 : Int) n (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))))
  ** (intArray.full a n (((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))))

noncomputable def array_swap_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : (((@Zlength Int) (l2)) = n)) ,
  (intArray.full b n (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))))
  ** (intArray.full a n (((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))))
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((@Zlength Int) (l1)) = n) ” &&
  “ (((@Zlength Int) (l2)) = n) ”
  &&  (((a + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a i (0 : Int) n (((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))))
  ** (intArray.full b n (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))))

noncomputable def array_swap_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l1)) = n)) (PreH7 : (((@Zlength Int) (l2)) = n)) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth i (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))) (0 : Int))) ((((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))))))
  ** (intArray.full b n (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))))
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((@Zlength Int) (l1)) = n) ” &&
  “ (((@Zlength Int) (l2)) = n) ”
  &&  (((b + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i b i (0 : Int) n (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))))
  ** (intArray.full a n ((@replace_Znth Int) (i) ((Znth i (((@sublist Int) ((0 : Int)) (i) (l1)) ++ ((@sublist Int) (i) (n) (l2))) (0 : Int))) ((((@sublist Int) ((0 : Int)) (i) (l2)) ++ ((@sublist Int) (i) (n) (l1))))))

noncomputable def array_vector_sum_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l1 (0 : Int))) ∧ ((Znth i l1 (0 : Int)) < 100)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l2 (0 : Int))) ∧ ((Znth i l2 (0 : Int)) < 100)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (uintArray.full a n l1)
  ** (uintArray.full b n l2)
  ** (uintArray.undef_full ret n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_vector_sum_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (b : Int) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int)))))) ,
  (uintArray.seg ret (0 : Int) (i + 1) (l3 ++ (((Znth i l1 (0 : Int)) + (Znth i l2 (0 : Int))) :: (@List.nil Int))))
  ** (uintArray.undef_seg ret (i + 1) n)
  ** (uintArray.full b n l2)
  ** (uintArray.full a n l1)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_vector_sum_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (b : Int) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int)))))) ,
  (uintArray.seg ret (0 : Int) (i + 1) (l3 ++ (((Znth i l1 (0 : Int)) + (Znth i l2 (0 : Int))) :: (@List.nil Int))))
  ** (uintArray.undef_seg ret (i + 1) n)
  ** (uintArray.full b n l2)
  ** (uintArray.full a n l1)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ret" ) )) # Ptr |-> (ret))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_vector_sum_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l1 (0 : Int))) ∧ ((Znth i l1 (0 : Int)) < 100)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l2 (0 : Int))) ∧ ((Znth i l2 (0 : Int)) < 100)))) ,
  (uintArray.full a n l1)
  ** (uintArray.full b n l2)
  ** (uintArray.undef_full ret n)
|--
  EX l3 : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ (((@Zlength Int) (l3)) = (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int))))) ”
  &&  (uintArray.seg ret (0 : Int) (0 : Int) l3)
  ** (uintArray.undef_seg ret (0 : Int) n)
  ** (uintArray.full a n l1)
  ** (uintArray.full b n l2)
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l1 (0 : Int))) ∧ ((Znth i l1 (0 : Int)) < 100)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l2 (0 : Int))) ∧ ((Znth i l2 (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k (@List.nil Int) (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int))))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def array_vector_sum_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l1 (0 : Int))) ∧ ((Znth i l1 (0 : Int)) < 100)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l2 (0 : Int))) ∧ ((Znth i l2 (0 : Int)) < 100)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k (@List.nil Int) (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int)))))

noncomputable def array_vector_sum_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l1 (0 : Int))) ∧ ((Znth i l1 (0 : Int)) < 100)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l2 (0 : Int))) ∧ ((Znth i l2 (0 : Int)) < 100)))) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def array_vector_sum_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (b : Int) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int)))))) ,
  (uintArray.seg ret (0 : Int) (i + 1) (l3 ++ (((Znth i l1 (0 : Int)) + (Znth i l2 (0 : Int))) :: (@List.nil Int))))
  ** (uintArray.undef_seg ret (i + 1) n)
  ** (uintArray.full b n l2)
  ** (uintArray.full a n l1)
|--
  EX l3_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ (((@Zlength Int) (l3_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k l3_2 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int))))) ”
  &&  (uintArray.seg ret (0 : Int) (i + 1) l3_2)
  ** (uintArray.undef_seg ret (i + 1) n)
  ** (uintArray.full a n l1)
  ** (uintArray.full b n l2)
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int)))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k (l3 ++ (((Znth i l1 (0 : Int)) + (Znth i l2 (0 : Int))) :: (@List.nil Int))) (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int))))) ” &&
  “ (((@Zlength Int) ((l3 ++ (((Znth i l1 (0 : Int)) + (Znth i l2 (0 : Int))) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def array_vector_sum_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int)))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k (l3 ++ (((Znth i l1 (0 : Int)) + (Znth i l2 (0 : Int))) :: (@List.nil Int))) (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int)))))

noncomputable def array_vector_sum_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int)))))) ,
  (((@Zlength Int) ((l3 ++ (((Znth i l1 (0 : Int)) + (Znth i l2 (0 : Int))) :: (@List.nil Int))))) = (i + 1))

noncomputable def array_vector_sum_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (b : Int) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int)))))) ,
  (uintArray.seg ret (0 : Int) i l3)
  ** (uintArray.undef_seg ret i n)
  ** (uintArray.full a n l1)
  ** (uintArray.full b n l2)
|--
  EX l3_2 : (List Int),
  “ (((@Zlength Int) (l3_2)) = n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l3_2 (0 : Int)) = ((Znth i_2 l1 (0 : Int)) + (Znth i_2 l2 (0 : Int))))) ”
  &&  (uintArray.full a n l1)
  ** (uintArray.full b n l2)
  ** (uintArray.full ret n l3_2)
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int)))))) ,
  TT && emp 
|--
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l3 (0 : Int)) = ((Znth i_2 l1 (0 : Int)) + (Znth i_2 l2 (0 : Int))))) ”
  &&  emp
)

noncomputable def array_vector_sum_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int)))))) ,
  forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l3 (0 : Int)) = ((Znth i_2 l1 (0 : Int)) + (Znth i_2 l2 (0 : Int)))))

noncomputable def array_vector_sum_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (b : Int) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int)))))) ,
  (uintArray.seg ret (0 : Int) i l3)
  ** (uintArray.undef_seg ret i n)
  ** (uintArray.full a n l1)
  ** (uintArray.full b n l2)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ (((@Zlength Int) (l3)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int))))) ”
  &&  (((a + (i * sizeof(UINT)))) # UInt |-> ((Znth i l1 (0 : Int))))
  ** (uintArray.missing_i a i (0 : Int) n l1)
  ** (uintArray.seg ret (0 : Int) i l3)
  ** (uintArray.undef_seg ret i n)
  ** (uintArray.full b n l2)

noncomputable def array_vector_sum_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (b : Int) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int)))))) ,
  (uintArray.full a n l1)
  ** (uintArray.seg ret (0 : Int) i l3)
  ** (uintArray.undef_seg ret i n)
  ** (uintArray.full b n l2)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ (((@Zlength Int) (l3)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int))))) ”
  &&  (((b + (i * sizeof(UINT)))) # UInt |-> ((Znth i l2 (0 : Int))))
  ** (uintArray.missing_i b i (0 : Int) n l2)
  ** (uintArray.full a n l1)
  ** (uintArray.seg ret (0 : Int) i l3)
  ** (uintArray.undef_seg ret i n)

noncomputable def array_vector_sum_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (ret : Int) (a : Int) (b : Int) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int)))))) ,
  (uintArray.full b n l2)
  ** (uintArray.full a n l1)
  ** (uintArray.seg ret (0 : Int) i l3)
  ** (uintArray.undef_seg ret i n)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ (((@Zlength Int) (l3)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) + (Znth k l2 (0 : Int))))) ”
  &&  (((ret + (i * sizeof(UINT)))) # UInt |->_)
  ** (uintArray.undef_seg ret (i + 1) n)
  ** (uintArray.full b n l2)
  ** (uintArray.full a n l1)
  ** (uintArray.seg ret (0 : Int) i l3)

noncomputable def pointwise_mul_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (c : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l1 (0 : Int))) ∧ ((Znth i l1 (0 : Int)) < 100)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l2 (0 : Int))) ∧ ((Znth i l2 (0 : Int)) < 100)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (uintArray.full a n l1)
  ** (uintArray.full b n l2)
  ** (uintArray.undef_full c n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def pointwise_mul_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (c : Int) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int)))))) ,
  (uintArray.seg c (0 : Int) (i + 1) (l3 ++ (((Znth i l1 (0 : Int)) * (Znth i l2 (0 : Int))) :: (@List.nil Int))))
  ** (uintArray.undef_seg c (i + 1) n)
  ** (uintArray.full b n l2)
  ** (uintArray.full a n l1)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def pointwise_mul_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (c : Int) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int)))))) ,
  (uintArray.seg c (0 : Int) (i + 1) (l3 ++ (((Znth i l1 (0 : Int)) * (Znth i l2 (0 : Int))) :: (@List.nil Int))))
  ** (uintArray.undef_seg c (i + 1) n)
  ** (uintArray.full b n l2)
  ** (uintArray.full a n l1)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def pointwise_mul_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (c : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l1 (0 : Int))) ∧ ((Znth i l1 (0 : Int)) < 100)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l2 (0 : Int))) ∧ ((Znth i l2 (0 : Int)) < 100)))) ,
  (uintArray.full a n l1)
  ** (uintArray.full b n l2)
  ** (uintArray.undef_full c n)
|--
  EX l3 : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ (((@Zlength Int) (l3)) = (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int))))) ”
  &&  (uintArray.seg c (0 : Int) (0 : Int) l3)
  ** (uintArray.undef_seg c (0 : Int) n)
  ** (uintArray.full a n l1)
  ** (uintArray.full b n l2)
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l1 (0 : Int))) ∧ ((Znth i l1 (0 : Int)) < 100)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l2 (0 : Int))) ∧ ((Znth i l2 (0 : Int)) < 100)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k (@List.nil Int) (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int))))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def pointwise_mul_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l1 (0 : Int))) ∧ ((Znth i l1 (0 : Int)) < 100)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l2 (0 : Int))) ∧ ((Znth i l2 (0 : Int)) < 100)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k (@List.nil Int) (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int)))))

noncomputable def pointwise_mul_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l1 (0 : Int))) ∧ ((Znth i l1 (0 : Int)) < 100)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i l2 (0 : Int))) ∧ ((Znth i l2 (0 : Int)) < 100)))) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def pointwise_mul_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (c : Int) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int)))))) ,
  (uintArray.seg c (0 : Int) (i + 1) (l3 ++ (((Znth i l1 (0 : Int)) * (Znth i l2 (0 : Int))) :: (@List.nil Int))))
  ** (uintArray.undef_seg c (i + 1) n)
  ** (uintArray.full b n l2)
  ** (uintArray.full a n l1)
|--
  EX l3_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ (((@Zlength Int) (l3_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k l3_2 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int))))) ”
  &&  (uintArray.seg c (0 : Int) (i + 1) l3_2)
  ** (uintArray.undef_seg c (i + 1) n)
  ** (uintArray.full a n l1)
  ** (uintArray.full b n l2)
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int)))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k (l3 ++ (((Znth i l1 (0 : Int)) * (Znth i l2 (0 : Int))) :: (@List.nil Int))) (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int))))) ” &&
  “ (((@Zlength Int) ((l3 ++ (((Znth i l1 (0 : Int)) * (Znth i l2 (0 : Int))) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def pointwise_mul_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int)))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k (l3 ++ (((Znth i l1 (0 : Int)) * (Znth i l2 (0 : Int))) :: (@List.nil Int))) (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int)))))

noncomputable def pointwise_mul_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int)))))) ,
  (((@Zlength Int) ((l3 ++ (((Znth i l1 (0 : Int)) * (Znth i l2 (0 : Int))) :: (@List.nil Int))))) = (i + 1))

noncomputable def pointwise_mul_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (c : Int) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int)))))) ,
  (uintArray.seg c (0 : Int) i l3)
  ** (uintArray.undef_seg c i n)
  ** (uintArray.full a n l1)
  ** (uintArray.full b n l2)
|--
  EX l3_2 : (List Int),
  “ (((@Zlength Int) (l3_2)) = n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l3_2 (0 : Int)) = ((Znth i_2 l1 (0 : Int)) * (Znth i_2 l2 (0 : Int))))) ”
  &&  (uintArray.full a n l1)
  ** (uintArray.full b n l2)
  ** (uintArray.full c n l3_2)
) ∨
(
forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int)))))) ,
  TT && emp 
|--
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l3 (0 : Int)) = ((Znth i_2 l1 (0 : Int)) * (Znth i_2 l2 (0 : Int))))) ”
  &&  emp
)

noncomputable def pointwise_mul_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int)))))) ,
  forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l3 (0 : Int)) = ((Znth i_2 l1 (0 : Int)) * (Znth i_2 l2 (0 : Int)))))

noncomputable def pointwise_mul_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (c : Int) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int)))))) ,
  (uintArray.seg c (0 : Int) i l3)
  ** (uintArray.undef_seg c i n)
  ** (uintArray.full a n l1)
  ** (uintArray.full b n l2)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ (((@Zlength Int) (l3)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int))))) ”
  &&  (((a + (i * sizeof(UINT)))) # UInt |-> ((Znth i l1 (0 : Int))))
  ** (uintArray.missing_i a i (0 : Int) n l1)
  ** (uintArray.seg c (0 : Int) i l3)
  ** (uintArray.undef_seg c i n)
  ** (uintArray.full b n l2)

noncomputable def pointwise_mul_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (c : Int) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int)))))) ,
  (uintArray.full a n l1)
  ** (uintArray.seg c (0 : Int) i l3)
  ** (uintArray.undef_seg c i n)
  ** (uintArray.full b n l2)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ (((@Zlength Int) (l3)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int))))) ”
  &&  (((b + (i * sizeof(UINT)))) # UInt |-> ((Znth i l2 (0 : Int))))
  ** (uintArray.missing_i b i (0 : Int) n l2)
  ** (uintArray.full a n l1)
  ** (uintArray.seg c (0 : Int) i l3)
  ** (uintArray.undef_seg c i n)

noncomputable def pointwise_mul_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l1 : (List Int)) (l2 : (List Int)) (a : Int) (b : Int) (c : Int) (n : Int) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < 100)) (PreH6 : (((@Zlength Int) (l3)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int)))))) ,
  (uintArray.full b n l2)
  ** (uintArray.full a n l1)
  ** (uintArray.seg c (0 : Int) i l3)
  ** (uintArray.undef_seg c i n)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ (((@Zlength Int) (l3)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k l2 (0 : Int))) ∧ ((Znth k l2 (0 : Int)) < 100))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l3 (0 : Int)) = ((Znth k l1 (0 : Int)) * (Znth k l2 (0 : Int))))) ”
  &&  (((c + (i * sizeof(UINT)))) # UInt |->_)
  ** (uintArray.undef_seg c (i + 1) n)
  ** (uintArray.full b n l2)
  ** (uintArray.full a n l1)
  ** (uintArray.seg c (0 : Int) i l3)

noncomputable def array_max_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((0 : Int) <= (Znth i l (0 : Int))))) ,
  ((( &( "max" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n l)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def array_max_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((0 : Int) <= (Znth i l (0 : Int))))) ,
  ((( &( "max" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_max_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((0 : Int) <= (Znth i l (0 : Int))))) ,
  ((( &( "max" ) )) # Int |-> ((-1)))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_max_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) > v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH8 : ((i = (0 : Int)) -> (v = (-1)))) (PreH9 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  (intArray.full a n l)
  ** ((( &( "max" ) )) # Int |-> ((Znth i l (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_max_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) > v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH8 : ((i = (0 : Int)) -> (v = (-1)))) (PreH9 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  (intArray.full a n l)
  ** ((( &( "max" ) )) # Int |-> ((Znth i l (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_max_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) <= v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH8 : ((i = (0 : Int)) -> (v = (-1)))) (PreH9 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  (intArray.full a n l)
  ** ((( &( "max" ) )) # Int |-> (v))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_max_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) <= v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH8 : ((i = (0 : Int)) -> (v = (-1)))) (PreH9 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  (intArray.full a n l)
  ** ((( &( "max" ) )) # Int |-> (v))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_max_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((0 : Int) <= (Znth i l (0 : Int))))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int)))) ” &&
  “ (((0 : Int) = (0 : Int)) -> ((-1) = (-1))) ” &&
  “ (((0 : Int) < (0 : Int)) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) ∧ ((-1) = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k l (0 : Int)) <= (-1))))) ”
  &&  (intArray.full a n l)

noncomputable def array_max_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) > v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH8 : ((i = (0 : Int)) -> (v = (-1)))) (PreH9 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int)))) ” &&
  “ (((i + 1) = (0 : Int)) -> ((Znth i l (0 : Int)) = (-1))) ” &&
  “ (((0 : Int) < (i + 1)) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) ∧ ((Znth i l (0 : Int)) = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k l (0 : Int)) <= (Znth i l (0 : Int)))))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) > v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH8 : ((i = (0 : Int)) -> (v = (-1)))) (PreH9 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  TT && emp 
|--
  “ (((0 : Int) < (i + 1)) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) ∧ ((Znth i l (0 : Int)) = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k l (0 : Int)) <= (Znth i l (0 : Int)))))) ”
  &&  emp
)

noncomputable def array_max_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) > v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH8 : ((i = (0 : Int)) -> (v = (-1)))) (PreH9 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  (((0 : Int) < (i + 1)) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) ∧ ((Znth i l (0 : Int)) = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k l (0 : Int)) <= (Znth i l (0 : Int))))))

noncomputable def array_max_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) <= v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH8 : ((i = (0 : Int)) -> (v = (-1)))) (PreH9 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  (intArray.full a n l)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int)))) ” &&
  “ (((i + 1) = (0 : Int)) -> (v = (-1))) ” &&
  “ (((0 : Int) < (i + 1)) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k l (0 : Int)) <= v)))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) <= v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH8 : ((i = (0 : Int)) -> (v = (-1)))) (PreH9 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  TT && emp 
|--
  “ (((0 : Int) < (i + 1)) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k l (0 : Int)) <= v)))) ”
  &&  emp
)

noncomputable def array_max_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) <= v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH8 : ((i = (0 : Int)) -> (v = (-1)))) (PreH9 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  (((0 : Int) < (i + 1)) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k l (0 : Int)) <= v))))

noncomputable def array_max_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH7 : ((i = (0 : Int)) -> (v = (-1)))) (PreH8 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  (intArray.full a n l)
|--
  “ ((n = (0 : Int)) -> (v = (-1))) ” &&
  “ (((0 : Int) < n) -> (exists (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) ∧ (v = (Znth i_2 l (0 : Int)))) ∧ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l (0 : Int)) <= v)))) ”
  &&  (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH7 : ((i = (0 : Int)) -> (v = (-1)))) (PreH8 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  TT && emp 
|--
  “ (((0 : Int) < n) -> (exists (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) ∧ (v = (Znth i_2 l (0 : Int)))) ∧ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l (0 : Int)) <= v)))) ”
  &&  emp
)

noncomputable def array_max_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH7 : ((i = (0 : Int)) -> (v = (-1)))) (PreH8 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  (((0 : Int) < n) -> (exists (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) ∧ (v = (Znth i_2 l (0 : Int)))) ∧ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l (0 : Int)) <= v))))

noncomputable def array_max_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH7 : ((i = (0 : Int)) -> (v = (-1)))) (PreH8 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  (intArray.full a n l)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int)))) ” &&
  “ ((i = (0 : Int)) -> (v = (-1))) ” &&
  “ (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v)))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)

noncomputable def array_max_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) > v)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int))))) (PreH8 : ((i = (0 : Int)) -> (v = (-1)))) (PreH9 : (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v))))) ,
  (intArray.full a n l)
|--
  “ ((Znth i l (0 : Int)) > v) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((0 : Int) <= (Znth k l (0 : Int)))) ” &&
  “ ((i = (0 : Int)) -> (v = (-1))) ” &&
  “ (((0 : Int) < i) -> (exists (k : Int), ((((0 : Int) <= k) ∧ (k < i)) ∧ (v = (Znth k l (0 : Int)))) ∧ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) <= v)))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)

noncomputable def memset_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.undef_full a n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memset_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (value : Int) (l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) = value))) ,
  (intArray.seg a (0 : Int) (i + 1) (l ++ (value :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def memset_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (value : Int) (l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) = value))) ,
  (intArray.seg a (0 : Int) (i + 1) (l ++ (value :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def memset_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (n : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  (intArray.undef_full a n)
|--
  EX l : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((@Zlength Int) (l)) = (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k l (0 : Int)) = value)) ”
  &&  (intArray.seg a (0 : Int) (0 : Int) l)
  ** (intArray.undef_seg a (0 : Int) n)
) ∨
(
forall (n : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k (@List.nil Int) (0 : Int)) = value)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def memset_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k (@List.nil Int) (0 : Int)) = value))

noncomputable def memset_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def memset_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (n : Int) (value : Int) (l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) = value))) ,
  (intArray.seg a (0 : Int) (i + 1) (l ++ (value :: (@List.nil Int))))
  ** (intArray.undef_seg a (i + 1) n)
|--
  EX l_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((@Zlength Int) (l_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k l_2 (0 : Int)) = value)) ”
  &&  (intArray.seg a (0 : Int) (i + 1) l_2)
  ** (intArray.undef_seg a (i + 1) n)
) ∨
(
forall (n : Int) (value : Int) (l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) = value))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k (l ++ (value :: (@List.nil Int))) (0 : Int)) = value)) ” &&
  “ (((@Zlength Int) ((l ++ (value :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def memset_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (value : Int) (l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) = value))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k (l ++ (value :: (@List.nil Int))) (0 : Int)) = value))

noncomputable def memset_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (value : Int) (l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) = value))) ,
  (((@Zlength Int) ((l ++ (value :: (@List.nil Int))))) = (i + 1))

noncomputable def memset_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (n : Int) (value : Int) (l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) = value))) ,
  (intArray.seg a (0 : Int) i l)
  ** (intArray.undef_seg a i n)
|--
  EX l_2 : (List Int),
  “ (((@Zlength Int) (l_2)) = n) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l_2 (0 : Int)) = value)) ”
  &&  (intArray.full a n l_2)
) ∨
(
forall (n : Int) (value : Int) (l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) = value))) ,
  TT && emp 
|--
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l (0 : Int)) = value)) ”
  &&  emp
)

noncomputable def memset_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (value : Int) (l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) = value))) ,
  forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((Znth i_2 l (0 : Int)) = value))

noncomputable def memset_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (value : Int) (l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((@Zlength Int) (l)) = i)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) = value))) ,
  (intArray.seg a (0 : Int) i l)
  ** (intArray.undef_seg a i n)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((@Zlength Int) (l)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k l (0 : Int)) = value)) ”
  &&  (((a + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg a (i + 1) n)
  ** (intArray.seg a (0 : Int) i l)

noncomputable def array_to_list_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "tail" ) )) # Ptr |->_)
  ** ((( &( "head" ) )) # Ptr |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_to_list_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "tail" ) )) # Ptr |->_)
  ** ((( &( "head" ) )) # Ptr |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_to_list_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "tail" ) )) # Ptr |->_)
  ** ((( &( "head" ) )) # Ptr |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def array_to_list_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "tail" ) )) # Ptr |-> (retval))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_to_list_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) (head : Int) (tail : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (head ≠ (0 : Int))) (PreH7 : (tail ≠ (0 : Int))) (PreH8 : ((0 : Int) < n)) (PreH9 : (n < INT_MAX)) (PreH10 : (v = ((@Znth Int) ((i - 1)) (l) ((0 : Int))))) ,
  ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> ((Znth i l (0 : Int))))
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "tail" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** (sllseg head tail ((@sublist Int) ((0 : Int)) ((i - 1)) (l)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def array_to_list_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) (head : Int) (tail : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (head ≠ (0 : Int))) (PreH7 : (tail ≠ (0 : Int))) (PreH8 : ((0 : Int) < n)) (PreH9 : (n < INT_MAX)) (PreH10 : (v = ((@Znth Int) ((i - 1)) (l) ((0 : Int))))) ,
  ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> ((Znth i l (0 : Int))))
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** (intArray.full a n l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "tail" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** (sllseg head tail ((@sublist Int) ((0 : Int)) ((i - 1)) (l)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def array_to_list_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (a : Int) (n : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** (intArray.full a n l)
|--
  EX v : Int,
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < INT_MAX) ” &&
  “ (v = ((@Znth Int) ((1 - 1)) (l) ((0 : Int)))) ”
  &&  ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** (sllseg retval retval ((@sublist Int) ((0 : Int)) ((1 - 1)) (l)))
  ** (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) ((1 - 1)) (l)) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def array_to_list_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (((@sublist Int) ((0 : Int)) ((1 - 1)) (l)) = (@List.nil Int))

noncomputable def array_to_list_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) (head : Int) (tail : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval_next = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (head ≠ (0 : Int))) (PreH7 : (tail ≠ (0 : Int))) (PreH8 : ((0 : Int) < n)) (PreH9 : (n < INT_MAX)) (PreH10 : (v = ((@Znth Int) ((i - 1)) (l) ((0 : Int))))) ,
  ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> ((Znth i l (0 : Int))))
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> (retval_next))
  ** (intArray.full a n l)
  ** ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** (sllseg head tail ((@sublist Int) ((0 : Int)) ((i - 1)) (l)))
|--
  EX v_2 : Int,
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (head ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < INT_MAX) ” &&
  “ (v_2 = ((@Znth Int) (((i + 1) - 1)) (l) ((0 : Int)))) ”
  &&  ((&(((retval) # struct "list") ->ₛ "data")) # Int |-> (v_2))
  ** ((&(((retval) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** (sllseg head retval ((@sublist Int) ((0 : Int)) (((i + 1) - 1)) (l)))
  ** (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (v : Int) (i : Int) (head : Int) (tail : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (head ≠ (0 : Int))) (PreH9 : (tail ≠ (0 : Int))) (PreH10 : ((0 : Int) < n)) (PreH11 : (n < INT_MAX)) (PreH12 : (v = ((@Znth Int) ((i - 1)) (l) ((0 : Int))))) ,
  ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** (sllseg head tail ((@sublist Int) ((0 : Int)) ((i - 1)) (l)))
|--
  “ ((Znth i l (0 : Int)) = ((@Znth Int) (((i + 1) - 1)) (l) ((0 : Int)))) ” &&
  “ ((Znth i l (0 : Int)) = ((@Znth Int) (((i + 1) - 1)) (l) ((0 : Int)))) ”
  &&  (sllseg head retval ((@sublist Int) ((0 : Int)) (((i + 1) - 1)) (l)))
)

noncomputable def array_to_list_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (v : Int) (i : Int) (head : Int) (tail : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (head ≠ (0 : Int))) (PreH9 : (tail ≠ (0 : Int))) (PreH10 : ((0 : Int) < n)) (PreH11 : (n < INT_MAX)) (PreH12 : (v = ((@Znth Int) ((i - 1)) (l) ((0 : Int))))) ,
  ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** (sllseg head tail ((@sublist Int) ((0 : Int)) ((i - 1)) (l)))
|--
  “ ((Znth i l (0 : Int)) = ((@Znth Int) (((i + 1) - 1)) (l) ((0 : Int)))) ”

noncomputable def array_to_list_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (v : Int) (i : Int) (head : Int) (tail : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (head ≠ (0 : Int))) (PreH9 : (tail ≠ (0 : Int))) (PreH10 : ((0 : Int) < n)) (PreH11 : (n < INT_MAX)) (PreH12 : (v = ((@Znth Int) ((i - 1)) (l) ((0 : Int))))) ,
  ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** (sllseg head tail ((@sublist Int) ((0 : Int)) ((i - 1)) (l)))
|--
  “ ((Znth i l (0 : Int)) = ((@Znth Int) (((i + 1) - 1)) (l) ((0 : Int)))) ”

noncomputable def array_to_list_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (v : Int) (i : Int) (head : Int) (tail : Int) (retval : Int) (retval_next : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (retval_next = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (head ≠ (0 : Int))) (PreH9 : (tail ≠ (0 : Int))) (PreH10 : ((0 : Int) < n)) (PreH11 : (n < INT_MAX)) (PreH12 : (v = ((@Znth Int) ((i - 1)) (l) ((0 : Int))))) ,
  ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> (retval))
  ** (sllseg head tail ((@sublist Int) ((0 : Int)) ((i - 1)) (l)))
|--
  (sllseg head retval ((@sublist Int) ((0 : Int)) (((i + 1) - 1)) (l)))

noncomputable def array_to_list_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (head ≠ (0 : Int))) (PreH5 : (tail ≠ (0 : Int))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < INT_MAX)) (PreH8 : (v = ((@Znth Int) ((i - 1)) (l) ((0 : Int))))) ,
  ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** (sllseg head tail ((@sublist Int) ((0 : Int)) ((i - 1)) (l)))
  ** (intArray.full a n l)
|--
  (sll head l)
  ** (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) (v : Int) (i : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (i >= n)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (head ≠ (0 : Int))) (PreH7 : (tail ≠ (0 : Int))) (PreH8 : ((0 : Int) < n)) (PreH9 : (n < INT_MAX)) (PreH10 : (v = ((@Znth Int) ((i - 1)) (l) ((0 : Int))))) ,
  ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** (sllseg head tail ((@sublist Int) ((0 : Int)) ((i - 1)) (l)))
|--
  EX x : Int, EX l0 : (List Int), EX y : Int,
  “ (head ≠ (0 : Int)) ” &&
  “ (l = (x :: l0)) ”
  &&  (sll y l0)
  ** ((&(((head) # struct "list") ->ₛ "next")) # Ptr |-> (y))
  ** ((&(((head) # struct "list") ->ₛ "data")) # Int |-> (x))
)

noncomputable def array_to_list_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) ,
  (intArray.full a n l)
|--
  (sll (0 : Int) l)
  ** (intArray.full a n l)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ (l = (@List.nil Int)) ”
  &&  emp
)

noncomputable def array_to_list_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) ,
  (l = (@List.nil Int))

noncomputable def array_to_list_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) ,
  (intArray.full a n l)
|--
  “ (n ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((a + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** (intArray.missing_i a (0 : Int) (0 : Int) n l)

noncomputable def array_to_list_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) ,
  (intArray.full a n l)
|--
  “ ((Znth (0 : Int) l (0 : Int)) = (Znth (0 : Int) l (0 : Int))) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (intArray.full a n l)

noncomputable def array_to_list_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (head ≠ (0 : Int))) (PreH5 : (tail ≠ (0 : Int))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < INT_MAX)) (PreH8 : (v = ((@Znth Int) ((i - 1)) (l) ((0 : Int))))) ,
  ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** (sllseg head tail ((@sublist Int) ((0 : Int)) ((i - 1)) (l)))
  ** (intArray.full a n l)
|--
  “ (i < n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (head ≠ (0 : Int)) ” &&
  “ (tail ≠ (0 : Int)) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < INT_MAX) ” &&
  “ (v = ((@Znth Int) ((i - 1)) (l) ((0 : Int)))) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n l)
  ** ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** (sllseg head tail ((@sublist Int) ((0 : Int)) ((i - 1)) (l)))

noncomputable def array_to_list_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.array_cases_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (a : Int) (n : Int) (v : Int) (i : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (head ≠ (0 : Int))) (PreH5 : (tail ≠ (0 : Int))) (PreH6 : ((0 : Int) < n)) (PreH7 : (n < INT_MAX)) (PreH8 : (v = ((@Znth Int) ((i - 1)) (l) ((0 : Int))))) ,
  (intArray.full a n l)
  ** ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** (sllseg head tail ((@sublist Int) ((0 : Int)) ((i - 1)) (l)))
|--
  “ ((Znth i l (0 : Int)) = (Znth i l (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (head ≠ (0 : Int)) ” &&
  “ (tail ≠ (0 : Int)) ” &&
  “ ((0 : Int) < n) ” &&
  “ (n < INT_MAX) ” &&
  “ (v = ((@Znth Int) ((i - 1)) (l) ((0 : Int)))) ”
  &&  (intArray.full a n l)
  ** ((&(((tail) # struct "list") ->ₛ "data")) # Int |-> (v))
  ** ((&(((tail) # struct "list") ->ₛ "next")) # Ptr |-> ((0 : Int)))
  ** (sllseg head tail ((@sublist Int) ((0 : Int)) ((i - 1)) (l)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_arr_sum_safety_wit_1 : arr_sum_safety_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_safety_wit_2 : arr_sum_safety_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_safety_wit_3 : arr_sum_safety_wit_3 (programVariables := programVariables)
  proof_of_arr_sum_safety_wit_4 : arr_sum_safety_wit_4 (programVariables := programVariables)
  proof_of_arr_sum_partial_solve_wit_1 : arr_sum_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_copy1_safety_wit_1 : array_copy1_safety_wit_1 (programVariables := programVariables)
  proof_of_array_copy1_safety_wit_2 : array_copy1_safety_wit_2 (programVariables := programVariables)
  proof_of_array_copy1_safety_wit_3 : array_copy1_safety_wit_3 (programVariables := programVariables)
  proof_of_array_copy1_partial_solve_wit_1 : array_copy1_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_copy1_partial_solve_wit_2 : array_copy1_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_array_concat_safety_wit_1 : array_concat_safety_wit_1 (programVariables := programVariables)
  proof_of_array_concat_safety_wit_2 : array_concat_safety_wit_2 (programVariables := programVariables)
  proof_of_array_concat_safety_wit_3 : array_concat_safety_wit_3 (programVariables := programVariables)
  proof_of_array_concat_safety_wit_4 : array_concat_safety_wit_4 (programVariables := programVariables)
  proof_of_array_concat_safety_wit_5 : array_concat_safety_wit_5 (programVariables := programVariables)
  proof_of_array_concat_safety_wit_6 : array_concat_safety_wit_6 (programVariables := programVariables)
  proof_of_array_concat_safety_wit_7 : array_concat_safety_wit_7 (programVariables := programVariables)
  proof_of_array_concat_partial_solve_wit_1 : array_concat_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_concat_partial_solve_wit_2 : array_concat_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_array_concat_partial_solve_wit_3 : array_concat_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_array_concat_partial_solve_wit_4 : array_concat_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_array_swap_safety_wit_1 : array_swap_safety_wit_1 (programVariables := programVariables)
  proof_of_array_swap_safety_wit_2 : array_swap_safety_wit_2 (programVariables := programVariables)
  proof_of_array_swap_safety_wit_3 : array_swap_safety_wit_3 (programVariables := programVariables)
  proof_of_array_swap_partial_solve_wit_1 : array_swap_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_swap_partial_solve_wit_2 : array_swap_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_array_swap_partial_solve_wit_3 : array_swap_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_array_swap_partial_solve_wit_4 : array_swap_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_array_vector_sum_safety_wit_1 : array_vector_sum_safety_wit_1 (programVariables := programVariables)
  proof_of_array_vector_sum_safety_wit_2 : array_vector_sum_safety_wit_2 (programVariables := programVariables)
  proof_of_array_vector_sum_safety_wit_3 : array_vector_sum_safety_wit_3 (programVariables := programVariables)
  proof_of_array_vector_sum_partial_solve_wit_1 : array_vector_sum_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_vector_sum_partial_solve_wit_2 : array_vector_sum_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_array_vector_sum_partial_solve_wit_3 : array_vector_sum_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_pointwise_mul_safety_wit_1 : pointwise_mul_safety_wit_1 (programVariables := programVariables)
  proof_of_pointwise_mul_safety_wit_2 : pointwise_mul_safety_wit_2 (programVariables := programVariables)
  proof_of_pointwise_mul_safety_wit_3 : pointwise_mul_safety_wit_3 (programVariables := programVariables)
  proof_of_pointwise_mul_partial_solve_wit_1 : pointwise_mul_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_pointwise_mul_partial_solve_wit_2 : pointwise_mul_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_pointwise_mul_partial_solve_wit_3 : pointwise_mul_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_array_max_safety_wit_1 : array_max_safety_wit_1 (programVariables := programVariables)
  proof_of_array_max_safety_wit_2 : array_max_safety_wit_2 (programVariables := programVariables)
  proof_of_array_max_safety_wit_3 : array_max_safety_wit_3 (programVariables := programVariables)
  proof_of_array_max_safety_wit_4 : array_max_safety_wit_4 (programVariables := programVariables)
  proof_of_array_max_safety_wit_5 : array_max_safety_wit_5 (programVariables := programVariables)
  proof_of_array_max_safety_wit_6 : array_max_safety_wit_6 (programVariables := programVariables)
  proof_of_array_max_safety_wit_7 : array_max_safety_wit_7 (programVariables := programVariables)
  proof_of_array_max_entail_wit_1 : array_max_entail_wit_1 (programVariables := programVariables)
  proof_of_array_max_partial_solve_wit_1 : array_max_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_max_partial_solve_wit_2 : array_max_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_memset_safety_wit_1 : memset_safety_wit_1 (programVariables := programVariables)
  proof_of_memset_safety_wit_2 : memset_safety_wit_2 (programVariables := programVariables)
  proof_of_memset_safety_wit_3 : memset_safety_wit_3 (programVariables := programVariables)
  proof_of_memset_partial_solve_wit_1 : memset_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_to_list_safety_wit_1 : array_to_list_safety_wit_1 (programVariables := programVariables)
  proof_of_array_to_list_safety_wit_2 : array_to_list_safety_wit_2 (programVariables := programVariables)
  proof_of_array_to_list_safety_wit_3 : array_to_list_safety_wit_3 (programVariables := programVariables)
  proof_of_array_to_list_safety_wit_4 : array_to_list_safety_wit_4 (programVariables := programVariables)
  proof_of_array_to_list_safety_wit_5 : array_to_list_safety_wit_5 (programVariables := programVariables)
  proof_of_array_to_list_safety_wit_6 : array_to_list_safety_wit_6 (programVariables := programVariables)
  proof_of_array_to_list_partial_solve_wit_1 : array_to_list_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_array_to_list_partial_solve_wit_2 : array_to_list_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_array_to_list_partial_solve_wit_3 : array_to_list_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_array_to_list_partial_solve_wit_4 : array_to_list_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_arr_sum_entail_wit_1 : arr_sum_entail_wit_1 (programVariables := programVariables)
  proof_of_arr_sum_entail_wit_2 : arr_sum_entail_wit_2 (programVariables := programVariables)
  proof_of_arr_sum_return_wit_1 : arr_sum_return_wit_1 (programVariables := programVariables)
  proof_of_array_copy1_entail_wit_1 : array_copy1_entail_wit_1 (programVariables := programVariables)
  proof_of_array_copy1_entail_wit_2 : array_copy1_entail_wit_2 (programVariables := programVariables)
  proof_of_array_copy1_return_wit_1 : array_copy1_return_wit_1 (programVariables := programVariables)
  proof_of_array_concat_entail_wit_1 : array_concat_entail_wit_1 (programVariables := programVariables)
  proof_of_array_concat_entail_wit_2 : array_concat_entail_wit_2 (programVariables := programVariables)
  proof_of_array_concat_entail_wit_3 : array_concat_entail_wit_3 (programVariables := programVariables)
  proof_of_array_concat_entail_wit_4 : array_concat_entail_wit_4 (programVariables := programVariables)
  proof_of_array_concat_return_wit_1 : array_concat_return_wit_1 (programVariables := programVariables)
  proof_of_array_swap_entail_wit_1 : array_swap_entail_wit_1 (programVariables := programVariables)
  proof_of_array_swap_entail_wit_2 : array_swap_entail_wit_2 (programVariables := programVariables)
  proof_of_array_swap_return_wit_1 : array_swap_return_wit_1 (programVariables := programVariables)
  proof_of_array_vector_sum_entail_wit_1 : array_vector_sum_entail_wit_1 (programVariables := programVariables)
  proof_of_array_vector_sum_entail_wit_2 : array_vector_sum_entail_wit_2 (programVariables := programVariables)
  proof_of_array_vector_sum_return_wit_1 : array_vector_sum_return_wit_1 (programVariables := programVariables)
  proof_of_pointwise_mul_entail_wit_1 : pointwise_mul_entail_wit_1 (programVariables := programVariables)
  proof_of_pointwise_mul_entail_wit_2 : pointwise_mul_entail_wit_2 (programVariables := programVariables)
  proof_of_pointwise_mul_return_wit_1 : pointwise_mul_return_wit_1 (programVariables := programVariables)
  proof_of_array_max_entail_wit_2_1 : array_max_entail_wit_2_1 (programVariables := programVariables)
  proof_of_array_max_entail_wit_2_2 : array_max_entail_wit_2_2 (programVariables := programVariables)
  proof_of_array_max_return_wit_1 : array_max_return_wit_1 (programVariables := programVariables)
  proof_of_memset_entail_wit_1 : memset_entail_wit_1 (programVariables := programVariables)
  proof_of_memset_entail_wit_2 : memset_entail_wit_2 (programVariables := programVariables)
  proof_of_memset_return_wit_1 : memset_return_wit_1 (programVariables := programVariables)
  proof_of_array_to_list_entail_wit_1 : array_to_list_entail_wit_1 (programVariables := programVariables)
  proof_of_array_to_list_entail_wit_2 : array_to_list_entail_wit_2 (programVariables := programVariables)
  proof_of_array_to_list_return_wit_1 : array_to_list_return_wit_1 (programVariables := programVariables)
  proof_of_array_to_list_return_wit_2 : array_to_list_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.array_cases_goal
