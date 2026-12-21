import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program
import SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program_spec
import SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program
open SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P1018_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def clear_big_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) ,
  ((( &( "t" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** (intArray.full_shape a 40)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def clear_big_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (l : (List Int)) (t : Int) ,
forall (PreH1 : ((0 : Int) <= t)) (PreH2 : (t <= 40)) (PreH3 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (l)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.full a 40 l)
|--
  “ (40 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 40) ”

noncomputable def clear_big_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (l)))) ,
  (intArray.full a 40 ((@replace_Znth Int) (t) ((0 : Int)) (l)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ ((t + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + 1)) ”

noncomputable def clear_big_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (l)))) ,
  (intArray.full a 40 ((@replace_Znth Int) (t) ((0 : Int)) (l)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def clear_big_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (l)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.full a 40 l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def clear_big_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) ,
  (intArray.full_shape a 40)
|--
  EX l : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 40) ” &&
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (l))) ”
  &&  (intArray.full a 40 l)
) ∨
(
forall (a : Int) ,
  (intArray.full_shape a 40)
|--
  EX l : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 40) ” &&
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (l))) ”
  &&  (intArray.full a 40 l)
)

noncomputable def clear_big_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (l)))) ,
  (intArray.full a 40 ((@replace_Znth Int) (t) ((0 : Int)) (l)))
|--
  EX l_2 : (List Int),
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) <= 40) ” &&
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((t + 1)) (l_2))) ”
  &&  (intArray.full a 40 l_2)
) ∨
(
forall (l : (List Int)) (t : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (l)))) ,
  TT && emp 
|--
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((t + 1)) (((@replace_Znth Int) (t) ((0 : Int)) (l))))) ”
  &&  emp
)

noncomputable def clear_big_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (t : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (l)))) ,
  ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((t + 1)) (((@replace_Znth Int) (t) ((0 : Int)) (l)))))

noncomputable def clear_big_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t >= 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (l)))) ,
  (intArray.full a 40 l)
|--
  EX out : (List Int),
  “ ((@Forall Int) ( Eq  ((0 : Int))) out) ”
  &&  (intArray.full a 40 out)
) ∨
(
forall (l : (List Int)) (t : Int) ,
forall (PreH1 : (t >= 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (l)))) ,
  TT && emp 
|--
  “ ((@Forall Int) ( Eq  ((0 : Int))) l) ”
  &&  emp
)

noncomputable def clear_big_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (t : Int) ,
forall (PreH1 : (t >= 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (l)))) ,
  ((@Forall Int) ( Eq  ((0 : Int))) l)

noncomputable def clear_big_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (l)))) ,
  (intArray.full a 40 l)
|--
  “ (t < 40) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t <= 40) ” &&
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (l))) ”
  &&  (((a + (t * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a t (0 : Int) 40 l)

noncomputable def copy_big_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (old : (List Int)) (dst : Int) (src : Int) ,
  ((( &( "t" ) )) # Int |->_)
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** (intArray.full dst 40 old)
  ** (intArray.full src 40 input)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def copy_big_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (dst : Int) (src : Int) (l : (List Int)) (t : Int) ,
forall (PreH1 : ((0 : Int) <= t)) (PreH2 : (t <= 40)) (PreH3 : (((@sublist Int) ((0 : Int)) (t) (l)) = ((@sublist Int) ((0 : Int)) (t) (input)))) ,
  ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.full dst 40 l)
  ** (intArray.full src 40 input)
|--
  “ (40 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 40) ”

noncomputable def copy_big_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (dst : Int) (src : Int) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Int) ((0 : Int)) (t) (l)) = ((@sublist Int) ((0 : Int)) (t) (input)))) ,
  (intArray.full dst 40 ((@replace_Znth Int) (t) ((Znth t input (0 : Int))) (l)))
  ** (intArray.full src 40 input)
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ ((t + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + 1)) ”

noncomputable def copy_big_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (dst : Int) (src : Int) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Int) ((0 : Int)) (t) (l)) = ((@sublist Int) ((0 : Int)) (t) (input)))) ,
  (intArray.full dst 40 ((@replace_Znth Int) (t) ((Znth t input (0 : Int))) (l)))
  ** (intArray.full src 40 input)
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def copy_big_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (old : (List Int)) (dst : Int) (src : Int) ,
  (intArray.full dst 40 old)
  ** (intArray.full src 40 input)
|--
  EX l : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 40) ” &&
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)) = ((@sublist Int) ((0 : Int)) ((0 : Int)) (input))) ”
  &&  (intArray.full dst 40 l)
  ** (intArray.full src 40 input)
) ∨
(
forall (input : (List Int)) (old : (List Int)) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (old)) = ((@sublist Int) ((0 : Int)) ((0 : Int)) (input))) ”
  &&  emp
)

noncomputable def copy_big_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (old : (List Int)) ,
  (((@sublist Int) ((0 : Int)) ((0 : Int)) (old)) = ((@sublist Int) ((0 : Int)) ((0 : Int)) (input)))

noncomputable def copy_big_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (dst : Int) (src : Int) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Int) ((0 : Int)) (t) (l)) = ((@sublist Int) ((0 : Int)) (t) (input)))) ,
  (intArray.full dst 40 ((@replace_Znth Int) (t) ((Znth t input (0 : Int))) (l)))
  ** (intArray.full src 40 input)
|--
  EX l_2 : (List Int),
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) <= 40) ” &&
  “ (((@sublist Int) ((0 : Int)) ((t + 1)) (l_2)) = ((@sublist Int) ((0 : Int)) ((t + 1)) (input))) ”
  &&  (intArray.full dst 40 l_2)
  ** (intArray.full src 40 input)
) ∨
(
forall (input : (List Int)) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Int) ((0 : Int)) (t) (l)) = ((@sublist Int) ((0 : Int)) (t) (input)))) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) ((t + 1)) (((@replace_Znth Int) (t) ((Znth t input (0 : Int))) (l)))) = ((@sublist Int) ((0 : Int)) ((t + 1)) (input))) ”
  &&  emp
)

noncomputable def copy_big_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Int) ((0 : Int)) (t) (l)) = ((@sublist Int) ((0 : Int)) (t) (input)))) ,
  (((@sublist Int) ((0 : Int)) ((t + 1)) (((@replace_Znth Int) (t) ((Znth t input (0 : Int))) (l)))) = ((@sublist Int) ((0 : Int)) ((t + 1)) (input)))

noncomputable def copy_big_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (dst : Int) (src : Int) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t >= 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Int) ((0 : Int)) (t) (l)) = ((@sublist Int) ((0 : Int)) (t) (input)))) ,
  (intArray.full dst 40 l)
  ** (intArray.full src 40 input)
|--
  (intArray.full dst 40 input)
  ** (intArray.full src 40 input)
) ∨
(
forall (input : (List Int)) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t >= 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Int) ((0 : Int)) (t) (l)) = ((@sublist Int) ((0 : Int)) (t) (input)))) ,
  TT && emp 
|--
  “ (l = input) ”
  &&  emp
)

noncomputable def copy_big_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t >= 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Int) ((0 : Int)) (t) (l)) = ((@sublist Int) ((0 : Int)) (t) (input)))) ,
  (l = input)

noncomputable def copy_big_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (dst : Int) (src : Int) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Int) ((0 : Int)) (t) (l)) = ((@sublist Int) ((0 : Int)) (t) (input)))) ,
  (intArray.full dst 40 l)
  ** (intArray.full src 40 input)
|--
  “ (t < 40) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t <= 40) ” &&
  “ (((@sublist Int) ((0 : Int)) (t) (l)) = ((@sublist Int) ((0 : Int)) (t) (input))) ”
  &&  (((src + (t * sizeof(INT)))) # Int |-> ((Znth t input (0 : Int))))
  ** (intArray.missing_i src t (0 : Int) 40 input)
  ** (intArray.full dst 40 l)

noncomputable def copy_big_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (dst : Int) (src : Int) (l : (List Int)) (t : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : (((@sublist Int) ((0 : Int)) (t) (l)) = ((@sublist Int) ((0 : Int)) (t) (input)))) ,
  (intArray.full src 40 input)
  ** (intArray.full dst 40 l)
|--
  “ (t < 40) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t <= 40) ” &&
  “ (((@sublist Int) ((0 : Int)) (t) (l)) = ((@sublist Int) ((0 : Int)) (t) (input))) ”
  &&  (((dst + (t * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dst t (0 : Int) 40 l)
  ** (intArray.full src 40 input)

noncomputable def append_product_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) ,
forall (PreH1 : ((0 : Int) <= digit)) (PreH2 : (digit <= 9)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) ,
  ((( &( "carry" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full value 40 input)
  ** (intArray.full factor 40 fac)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def append_product_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) ,
forall (PreH1 : ((0 : Int) <= digit)) (PreH2 : (digit <= 9)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) ,
  ((( &( "t" ) )) # Int |->_)
  ** ((( &( "carry" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full value 40 input)
  ** (intArray.full factor 40 fac)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def append_product_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : ((0 : Int) <= t)) (PreH2 : (t <= 40)) (PreH3 : ((0 : Int) <= digit)) (PreH4 : (digit <= 9)) (PreH5 : ((0 : Int) <= carry)) (PreH6 : (carry <= 18)) (PreH7 : (((@Zlength Int) (input)) = 40)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH14 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH15 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
  ** (intArray.full value 40 l)
  ** (intArray.full factor 40 fac)
|--
  “ (40 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 40) ”

noncomputable def append_product_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ ((((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry)) ”
) ∨
(
forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ ((((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry)) ”
)

noncomputable def append_product_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ ((((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) <= INT_MAX) ”

noncomputable def append_product_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ ((INT_MIN) <= (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry)) ”

noncomputable def append_product_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int))))) ”
) ∨
(
forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int))))) ”
)

noncomputable def append_product_safety_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) <= INT_MAX) ”

noncomputable def append_product_safety_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ ((INT_MIN) <= ((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int))))) ”

noncomputable def append_product_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ ((digit * (Znth t fac (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (digit * (Znth t fac (0 : Int)))) ”
) ∨
(
forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ ((digit * (Znth t fac (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (digit * (Znth t fac (0 : Int)))) ”
)

noncomputable def append_product_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ ((digit * (Znth t fac (0 : Int))) <= INT_MAX) ”

noncomputable def append_product_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ ((INT_MIN) <= (digit * (Znth t fac (0 : Int)))) ”

noncomputable def append_product_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
  ** (intArray.full factor 40 fac)
|--
  “ ((10 * (Znth t l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (10 * (Znth t l (0 : Int)))) ”
) ∨
(
forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
  ** (intArray.full factor 40 fac)
|--
  “ ((10 * (Znth t l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (10 * (Znth t l (0 : Int)))) ”
)

noncomputable def append_product_safety_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
  ** (intArray.full factor 40 fac)
|--
  “ ((10 * (Znth t l (0 : Int))) <= INT_MAX) ”

noncomputable def append_product_safety_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
  ** (intArray.full factor 40 fac)
|--
  “ ((INT_MIN) <= (10 * (Znth t l (0 : Int)))) ”

noncomputable def append_product_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
  ** (intArray.full value 40 l)
  ** (intArray.full factor 40 fac)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def append_product_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |-> ((((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry)))
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ (((((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) ≠ (INT_MIN)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def append_product_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
  ** ((( &( "v" ) )) # Int |-> ((((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry)))
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def append_product_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full value 40 ((@replace_Znth Int) (t) ((Z.rem (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) (l)))
  ** (intArray.full factor 40 fac)
  ** ((( &( "v" ) )) # Int |-> ((((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry)))
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ (((((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) ≠ (INT_MIN)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def append_product_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full value 40 ((@replace_Znth Int) (t) ((Z.rem (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) (l)))
  ** (intArray.full factor 40 fac)
  ** ((( &( "v" ) )) # Int |-> ((((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry)))
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> (carry))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def append_product_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full value 40 ((@replace_Znth Int) (t) ((Z.rem (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) (l)))
  ** (intArray.full factor 40 fac)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> ((Z.quot (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)))
|--
  “ ((t + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + 1)) ”

noncomputable def append_product_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full value 40 ((@replace_Znth Int) (t) ((Z.rem (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) (l)))
  ** (intArray.full factor 40 fac)
  ** ((( &( "value" ) )) # Ptr |-> (value))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "carry" ) )) # Int |-> ((Z.quot (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def append_product_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) ,
forall (PreH1 : ((0 : Int) <= digit)) (PreH2 : (digit <= 9)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) ,
  (intArray.full value 40 input)
  ** (intArray.full factor 40 fac)
|--
  EX l : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 40) ” &&
  “ ((0 : Int) <= digit) ” &&
  “ (digit <= 9) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 18) ” &&
  “ (((@Zlength Int) (input)) = 40) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) fac) ” &&
  “ (((@sublist Int) ((0 : Int)) (40) (l)) = ((@sublist Int) ((0 : Int)) (40) (input))) ” &&
  “ (((BigValue (((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))) + ((0 : Int) * (Z.pow (10) ((0 : Int))))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) ((0 : Int)) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) ((0 : Int)) (fac))))))) ”
  &&  (intArray.full value 40 l)
  ** (intArray.full factor 40 fac)
) ∨
(
forall (input : (List Int)) (fac : (List Int)) (digit : Int) ,
forall (PreH1 : ((0 : Int) <= digit)) (PreH2 : (digit <= 9)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) ,
  TT && emp 
|--
  “ (((BigValue (((@sublist Int) ((0 : Int)) ((0 : Int)) (input)))) + ((0 : Int) * (Z.pow (10) ((0 : Int))))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) ((0 : Int)) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) ((0 : Int)) (fac))))))) ” &&
  “ (((@Zlength Int) (input)) = 40) ”
  &&  emp
)

noncomputable def append_product_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (digit : Int) ,
forall (PreH1 : ((0 : Int) <= digit)) (PreH2 : (digit <= 9)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) ,
  (((BigValue (((@sublist Int) ((0 : Int)) ((0 : Int)) (input)))) + ((0 : Int) * (Z.pow (10) ((0 : Int))))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) ((0 : Int)) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) ((0 : Int)) (fac)))))))

noncomputable def append_product_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (digit : Int) ,
forall (PreH1 : ((0 : Int) <= digit)) (PreH2 : (digit <= 9)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) ,
  (((@Zlength Int) (input)) = 40)

noncomputable def append_product_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full value 40 ((@replace_Znth Int) (t) ((Z.rem (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) (l)))
  ** (intArray.full factor 40 fac)
|--
  EX l_2 : (List Int),
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) <= 40) ” &&
  “ ((0 : Int) <= digit) ” &&
  “ (digit <= 9) ” &&
  “ ((0 : Int) <= (Z.quot (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) ” &&
  “ ((Z.quot (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10) <= 18) ” &&
  “ (((@Zlength Int) (input)) = 40) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) l_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) fac) ” &&
  “ (((@sublist Int) ((t + 1)) (40) (l_2)) = ((@sublist Int) ((t + 1)) (40) (input))) ” &&
  “ (((BigValue (((@sublist Int) ((0 : Int)) ((t + 1)) (l_2)))) + ((Z.quot (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10) * (Z.pow (10) ((t + 1))))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) ((t + 1)) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) ((t + 1)) (fac))))))) ”
  &&  (intArray.full value 40 l_2)
  ** (intArray.full factor 40 fac)
) ∨
(
forall (input : (List Int)) (fac : (List Int)) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  TT && emp 
|--
  “ (((BigValue (((@sublist Int) ((0 : Int)) ((t + 1)) (((@replace_Znth Int) (t) ((Z.rem (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) (l)))))) + ((Z.quot (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10) * (Z.pow (10) ((t + 1))))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) ((t + 1)) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) ((t + 1)) (fac))))))) ” &&
  “ (((@sublist Int) ((t + 1)) (40) (((@replace_Znth Int) (t) ((Z.rem (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) (l)))) = ((@sublist Int) ((t + 1)) (40) (input))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@replace_Znth Int) (t) ((Z.rem (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) (l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (t) ((Z.rem (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) (l))) ” &&
  “ ((Z.quot (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10) <= 18) ” &&
  “ ((0 : Int) <= (Z.quot (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) ”
  &&  emp
)

noncomputable def append_product_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (((BigValue (((@sublist Int) ((0 : Int)) ((t + 1)) (((@replace_Znth Int) (t) ((Z.rem (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) (l)))))) + ((Z.quot (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10) * (Z.pow (10) ((t + 1))))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) ((t + 1)) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) ((t + 1)) (fac)))))))

noncomputable def append_product_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (((@sublist Int) ((t + 1)) (40) (((@replace_Znth Int) (t) ((Z.rem (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) (l)))) = ((@sublist Int) ((t + 1)) (40) (input)))

noncomputable def append_product_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@replace_Znth Int) (t) ((Z.rem (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) (l)))

noncomputable def append_product_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (t) ((Z.rem (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10)) (l)))

noncomputable def append_product_entail_wit_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  ((Z.quot (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10) <= 18)

noncomputable def append_product_entail_wit_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  ((0 : Int) <= (Z.quot (((10 * (Znth t l (0 : Int))) + (digit * (Znth t fac (0 : Int)))) + carry) 10))

noncomputable def append_product_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t >= 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full value 40 l)
  ** (intArray.full factor 40 fac)
|--
  EX out : (List Int),
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) out) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) out) ” &&
  “ ((BigValue (out)) = (Z.rem ((10 * (BigValue (input))) + (digit * (BigValue (fac)))) (Z.pow (10) (40)))) ”
  &&  (intArray.full value 40 out)
  ** (intArray.full factor 40 fac)
) ∨
(
forall (input : (List Int)) (fac : (List Int)) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t >= 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  TT && emp 
|--
  “ ((BigValue (l)) = (Z.rem ((10 * (BigValue (input))) + (digit * (BigValue (fac)))) (Z.pow (10) (40)))) ”
  &&  emp
)

noncomputable def append_product_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t >= 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  ((BigValue (l)) = (Z.rem ((10 * (BigValue (input))) + (digit * (BigValue (fac)))) (Z.pow (10) (40))))

noncomputable def append_product_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full value 40 l)
  ** (intArray.full factor 40 fac)
|--
  “ (t < 40) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t <= 40) ” &&
  “ ((0 : Int) <= digit) ” &&
  “ (digit <= 9) ” &&
  “ ((0 : Int) <= carry) ” &&
  “ (carry <= 18) ” &&
  “ (((@Zlength Int) (input)) = 40) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) fac) ” &&
  “ (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input))) ” &&
  “ (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac))))))) ”
  &&  (((value + (t * sizeof(INT)))) # Int |-> ((Znth t l (0 : Int))))
  ** (intArray.missing_i value t (0 : Int) 40 l)
  ** (intArray.full factor 40 fac)

noncomputable def append_product_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full value 40 l)
  ** (intArray.full factor 40 fac)
|--
  “ (t < 40) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t <= 40) ” &&
  “ ((0 : Int) <= digit) ” &&
  “ (digit <= 9) ” &&
  “ ((0 : Int) <= carry) ” &&
  “ (carry <= 18) ” &&
  “ (((@Zlength Int) (input)) = 40) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) fac) ” &&
  “ (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input))) ” &&
  “ (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac))))))) ”
  &&  (((factor + (t * sizeof(INT)))) # Int |-> ((Znth t fac (0 : Int))))
  ** (intArray.missing_i factor t (0 : Int) 40 fac)
  ** (intArray.full value 40 l)

noncomputable def append_product_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (fac : (List Int)) (value : Int) (factor : Int) (digit : Int) (l : (List Int)) (t : Int) (carry : Int) ,
forall (PreH1 : (t < 40)) (PreH2 : ((0 : Int) <= t)) (PreH3 : (t <= 40)) (PreH4 : ((0 : Int) <= digit)) (PreH5 : (digit <= 9)) (PreH6 : ((0 : Int) <= carry)) (PreH7 : (carry <= 18)) (PreH8 : (((@Zlength Int) (input)) = 40)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) fac)) (PreH15 : (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input)))) (PreH16 : (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac)))))))) ,
  (intArray.full factor 40 fac)
  ** (intArray.full value 40 l)
|--
  “ (t < 40) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t <= 40) ” &&
  “ ((0 : Int) <= digit) ” &&
  “ (digit <= 9) ” &&
  “ ((0 : Int) <= carry) ” &&
  “ (carry <= 18) ” &&
  “ (((@Zlength Int) (input)) = 40) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) fac) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) fac) ” &&
  “ (((@sublist Int) (t) (40) (l)) = ((@sublist Int) (t) (40) (input))) ” &&
  “ (((BigValue (((@sublist Int) ((0 : Int)) (t) (l)))) + (carry * (Z.pow (10) (t)))) = ((10 * (BigValue (((@sublist Int) ((0 : Int)) (t) (input))))) + (digit * (BigValue (((@sublist Int) ((0 : Int)) (t) (fac))))))) ”
  &&  (((value + (t * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i value t (0 : Int) 40 l)
  ** (intArray.full factor 40 fac)

noncomputable def greater_big_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) ,
forall (PreH1 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH2 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) ,
  ((( &( "t" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a 40 la)
  ** (intArray.full b 40 lb)
|--
  “ (39 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 39) ”

noncomputable def greater_big_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) (t : Int) ,
forall (PreH1 : ((-1) <= t)) (PreH2 : (t <= 39)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH7 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.full a 40 la)
  ** (intArray.full b 40 lb)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def greater_big_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) > (Znth t lb (0 : Int)))) (PreH2 : (t >= (0 : Int))) (PreH3 : ((-1) <= t)) (PreH4 : (t <= 39)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH9 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  (intArray.full b 40 lb)
  ** (intArray.full a 40 la)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def greater_big_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) < (Znth t lb (0 : Int)))) (PreH2 : ((Znth t la (0 : Int)) <= (Znth t lb (0 : Int)))) (PreH3 : (t >= (0 : Int))) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH10 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  (intArray.full b 40 lb)
  ** (intArray.full a 40 la)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def greater_big_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) >= (Znth t lb (0 : Int)))) (PreH2 : ((Znth t la (0 : Int)) <= (Znth t lb (0 : Int)))) (PreH3 : (t >= (0 : Int))) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH10 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  (intArray.full b 40 lb)
  ** (intArray.full a 40 la)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ ((t - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t - 1)) ”

noncomputable def greater_big_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) >= (Znth t lb (0 : Int)))) (PreH2 : ((Znth t la (0 : Int)) <= (Znth t lb (0 : Int)))) (PreH3 : (t >= (0 : Int))) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH10 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  (intArray.full b 40 lb)
  ** (intArray.full a 40 la)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def greater_big_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) (t : Int) ,
forall (PreH1 : (t < (0 : Int))) (PreH2 : ((-1) <= t)) (PreH3 : (t <= 39)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH8 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.full a 40 la)
  ** (intArray.full b 40 lb)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def greater_big_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) ,
forall (PreH1 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH2 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) ,
  (intArray.full a 40 la)
  ** (intArray.full b 40 lb)
|--
  “ ((-1) <= 39) ” &&
  “ (39 <= 39) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) la) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) lb) ” &&
  “ (((@sublist Int) ((39 + 1)) (40) (la)) = ((@sublist Int) ((39 + 1)) (40) (lb))) ”
  &&  (intArray.full a 40 la)
  ** (intArray.full b 40 lb)
) ∨
(
forall (la : (List Int)) (lb : (List Int)) ,
forall (PreH1 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH2 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) ,
  TT && emp 
|--
  “ (((@sublist Int) ((39 + 1)) (40) (la)) = ((@sublist Int) ((39 + 1)) (40) (lb))) ”
  &&  emp
)

noncomputable def greater_big_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) ,
forall (PreH1 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH2 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) ,
  (((@sublist Int) ((39 + 1)) (40) (la)) = ((@sublist Int) ((39 + 1)) (40) (lb)))

noncomputable def greater_big_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) >= (Znth t lb (0 : Int)))) (PreH2 : ((Znth t la (0 : Int)) <= (Znth t lb (0 : Int)))) (PreH3 : (t >= (0 : Int))) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH10 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  (intArray.full b 40 lb)
  ** (intArray.full a 40 la)
|--
  “ ((-1) <= (t - 1)) ” &&
  “ ((t - 1) <= 39) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) la) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) lb) ” &&
  “ (((@sublist Int) (((t - 1) + 1)) (40) (la)) = ((@sublist Int) (((t - 1) + 1)) (40) (lb))) ”
  &&  (intArray.full a 40 la)
  ** (intArray.full b 40 lb)
) ∨
(
forall (la : (List Int)) (lb : (List Int)) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) >= (Znth t lb (0 : Int)))) (PreH2 : ((Znth t la (0 : Int)) <= (Znth t lb (0 : Int)))) (PreH3 : (t >= (0 : Int))) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH10 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  TT && emp 
|--
  “ (((@sublist Int) (((t - 1) + 1)) (40) (la)) = ((@sublist Int) (((t - 1) + 1)) (40) (lb))) ”
  &&  emp
)

noncomputable def greater_big_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) >= (Znth t lb (0 : Int)))) (PreH2 : ((Znth t la (0 : Int)) <= (Znth t lb (0 : Int)))) (PreH3 : (t >= (0 : Int))) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH10 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  (((@sublist Int) (((t - 1) + 1)) (40) (la)) = ((@sublist Int) (((t - 1) + 1)) (40) (lb)))

noncomputable def greater_big_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) (t : Int) ,
forall (PreH1 : (t < (0 : Int))) (PreH2 : ((-1) <= t)) (PreH3 : (t <= 39)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH8 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  (intArray.full a 40 la)
  ** (intArray.full b 40 lb)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((BigValue (la)) <= (BigValue (lb))) ”
  &&  (intArray.full a 40 la)
  ** (intArray.full b 40 lb)
) ∨
(
forall (la : (List Int)) (lb : (List Int)) (t : Int) ,
forall (PreH1 : (t < (0 : Int))) (PreH2 : ((-1) <= t)) (PreH3 : (t <= 39)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH8 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  TT && emp 
|--
  “ ((BigValue (la)) <= (BigValue (lb))) ”
  &&  emp
)

noncomputable def greater_big_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (t : Int) ,
forall (PreH1 : (t < (0 : Int))) (PreH2 : ((-1) <= t)) (PreH3 : (t <= 39)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH8 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  ((BigValue (la)) <= (BigValue (lb)))

noncomputable def greater_big_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) < (Znth t lb (0 : Int)))) (PreH2 : ((Znth t la (0 : Int)) <= (Znth t lb (0 : Int)))) (PreH3 : (t >= (0 : Int))) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH10 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  (intArray.full b 40 lb)
  ** (intArray.full a 40 la)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((BigValue (la)) <= (BigValue (lb))) ”
  &&  (intArray.full a 40 la)
  ** (intArray.full b 40 lb)
) ∨
(
forall (la : (List Int)) (lb : (List Int)) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) < (Znth t lb (0 : Int)))) (PreH2 : ((Znth t la (0 : Int)) <= (Znth t lb (0 : Int)))) (PreH3 : (t >= (0 : Int))) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH10 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  TT && emp 
|--
  “ ((BigValue (la)) <= (BigValue (lb))) ”
  &&  emp
)

noncomputable def greater_big_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) < (Znth t lb (0 : Int)))) (PreH2 : ((Znth t la (0 : Int)) <= (Znth t lb (0 : Int)))) (PreH3 : (t >= (0 : Int))) (PreH4 : ((-1) <= t)) (PreH5 : (t <= 39)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH10 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  ((BigValue (la)) <= (BigValue (lb)))

noncomputable def greater_big_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) > (Znth t lb (0 : Int)))) (PreH2 : (t >= (0 : Int))) (PreH3 : ((-1) <= t)) (PreH4 : (t <= 39)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH9 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  (intArray.full b 40 lb)
  ** (intArray.full a 40 la)
|--
  “ (1 = 1) ” &&
  “ ((BigValue (la)) > (BigValue (lb))) ”
  &&  (intArray.full a 40 la)
  ** (intArray.full b 40 lb)
) ∨
(
forall (la : (List Int)) (lb : (List Int)) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) > (Znth t lb (0 : Int)))) (PreH2 : (t >= (0 : Int))) (PreH3 : ((-1) <= t)) (PreH4 : (t <= 39)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH9 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  TT && emp 
|--
  “ ((BigValue (la)) > (BigValue (lb))) ”
  &&  emp
)

noncomputable def greater_big_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) > (Znth t lb (0 : Int)))) (PreH2 : (t >= (0 : Int))) (PreH3 : ((-1) <= t)) (PreH4 : (t <= 39)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH9 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  ((BigValue (la)) > (BigValue (lb)))

noncomputable def greater_big_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) (t : Int) ,
forall (PreH1 : (t >= (0 : Int))) (PreH2 : ((-1) <= t)) (PreH3 : (t <= 39)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH8 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  (intArray.full a 40 la)
  ** (intArray.full b 40 lb)
|--
  “ (t >= (0 : Int)) ” &&
  “ ((-1) <= t) ” &&
  “ (t <= 39) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) la) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) lb) ” &&
  “ (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb))) ”
  &&  (((a + (t * sizeof(INT)))) # Int |-> ((Znth t la (0 : Int))))
  ** (intArray.missing_i a t (0 : Int) 40 la)
  ** (intArray.full b 40 lb)

noncomputable def greater_big_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) (t : Int) ,
forall (PreH1 : (t >= (0 : Int))) (PreH2 : ((-1) <= t)) (PreH3 : (t <= 39)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH8 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  (intArray.full a 40 la)
  ** (intArray.full b 40 lb)
|--
  “ (t >= (0 : Int)) ” &&
  “ ((-1) <= t) ” &&
  “ (t <= 39) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) la) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) lb) ” &&
  “ (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb))) ”
  &&  (((b + (t * sizeof(INT)))) # Int |-> ((Znth t lb (0 : Int))))
  ** (intArray.missing_i b t (0 : Int) 40 lb)
  ** (intArray.full a 40 la)

noncomputable def greater_big_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) <= (Znth t lb (0 : Int)))) (PreH2 : (t >= (0 : Int))) (PreH3 : ((-1) <= t)) (PreH4 : (t <= 39)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH9 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  (intArray.full b 40 lb)
  ** (intArray.full a 40 la)
|--
  “ ((Znth t la (0 : Int)) <= (Znth t lb (0 : Int))) ” &&
  “ (t >= (0 : Int)) ” &&
  “ ((-1) <= t) ” &&
  “ (t <= 39) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) la) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) lb) ” &&
  “ (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb))) ”
  &&  (((a + (t * sizeof(INT)))) # Int |-> ((Znth t la (0 : Int))))
  ** (intArray.missing_i a t (0 : Int) 40 la)
  ** (intArray.full b 40 lb)

noncomputable def greater_big_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (la : (List Int)) (lb : (List Int)) (a : Int) (b : Int) (t : Int) ,
forall (PreH1 : ((Znth t la (0 : Int)) <= (Znth t lb (0 : Int)))) (PreH2 : (t >= (0 : Int))) (PreH3 : ((-1) <= t)) (PreH4 : (t <= 39)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (9)) la)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (9)) lb)) (PreH9 : (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb)))) ,
  (intArray.full a 40 la)
  ** (intArray.full b 40 lb)
|--
  “ ((Znth t la (0 : Int)) <= (Znth t lb (0 : Int))) ” &&
  “ (t >= (0 : Int)) ” &&
  “ ((-1) <= t) ” &&
  “ (t <= 39) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) la) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) la) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) lb) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) lb) ” &&
  “ (((@sublist Int) ((t + 1)) (40) (la)) = ((@sublist Int) ((t + 1)) (40) (lb))) ”
  &&  (((b + (t * sizeof(INT)))) # Int |-> ((Znth t lb (0 : Int))))
  ** (intArray.missing_i b t (0 : Int) 40 lb)
  ** (intArray.full a 40 la)

noncomputable def P1018_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  ((( &( "t" ) )) # Int |->_)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** (intArray.full digits n input)
  ** (intArray.full_shape dp 13120)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P1018_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((0 : Int) <= t)) (PreH7 : (t <= 13120)) (PreH8 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (((8 * 41) * 40) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((8 * 41) * 40)) ”

noncomputable def P1018_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((0 : Int) <= t)) (PreH7 : (t <= 13120)) (PreH8 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((8 * 41) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (8 * 41)) ”

noncomputable def P1018_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((0 : Int) <= t)) (PreH7 : (t <= 13120)) (PreH8 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def P1018_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((0 : Int) <= t)) (PreH7 : (t <= 13120)) (PreH8 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (41 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 41) ”

noncomputable def P1018_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((0 : Int) <= t)) (PreH7 : (t <= 13120)) (PreH8 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (40 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 40) ”

noncomputable def P1018_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t < ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  (intArray.full dp 13120 ((@replace_Znth Int) (t) ((0 : Int)) (table)))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.full digits n input)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((t + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + 1)) ”

noncomputable def P1018_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t < ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  (intArray.full dp 13120 ((@replace_Znth Int) (t) ((0 : Int)) (table)))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.full digits n input)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1018_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t < ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P1018_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t >= ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P1018_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t >= ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1018_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t >= ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  ((( &( "pieces" ) )) # Int |->_)
  ** (intArray.full dp 13120 ((@replace_Znth Int) ((0 : Int)) (1) (table)))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** (intArray.full digits n input)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1018_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : (1 <= pieces)) (PreH7 : (pieces <= (k + 2))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH12 : (ProductTableProgress input table n pieces (0 : Int))) (PreH13 : ((pieces <= (k + 1)) -> ((BigValue (((@sublist Int) (((pieces * 41) * 40)) ((((pieces * 41) * 40) + 40)) (table)))) = (0 : Int)))) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def P1018_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : (1 <= pieces)) (PreH7 : (pieces <= (k + 2))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH12 : (ProductTableProgress input table n pieces (0 : Int))) (PreH13 : ((pieces <= (k + 1)) -> ((BigValue (((@sublist Int) (((pieces * 41) * 40)) ((((pieces * 41) * 40) + 40)) (table)))) = (0 : Int)))) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1018_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  ((( &( "best" ) )) # Ptr |->_)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((((pieces * 41) + endpoint) * 40) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((pieces * 41) + endpoint) * 40)) ”

noncomputable def P1018_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  ((( &( "best" ) )) # Ptr |->_)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (((pieces * 41) + endpoint) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((pieces * 41) + endpoint)) ”

noncomputable def P1018_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  ((( &( "best" ) )) # Ptr |->_)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((pieces * 41) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pieces * 41)) ”

noncomputable def P1018_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  ((( &( "best" ) )) # Ptr |->_)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (41 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 41) ”

noncomputable def P1018_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  ((( &( "best" ) )) # Ptr |->_)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (40 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 40) ”

noncomputable def P1018_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  ((( &( "cut" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Ptr |-> ((dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((pieces - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pieces - 1)) ”

noncomputable def P1018_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  ((( &( "cut" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Ptr |-> ((dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1018_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) ,
forall (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : (ProductTableProgress input table n pieces endpoint)) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  ((( &( "factor" ) )) # Ptr |->_)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (((((pieces - 1) * 41) + cut) * 40) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((pieces - 1) * 41) + cut) * 40)) ”

noncomputable def P1018_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) ,
forall (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : (ProductTableProgress input table n pieces endpoint)) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  ((( &( "factor" ) )) # Ptr |->_)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((((pieces - 1) * 41) + cut) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((pieces - 1) * 41) + cut)) ”

noncomputable def P1018_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) ,
forall (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : (ProductTableProgress input table n pieces endpoint)) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  ((( &( "factor" ) )) # Ptr |->_)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (((pieces - 1) * 41) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((pieces - 1) * 41)) ”

noncomputable def P1018_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) ,
forall (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : (ProductTableProgress input table n pieces endpoint)) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  ((( &( "factor" ) )) # Ptr |->_)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((pieces - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pieces - 1)) ”

noncomputable def P1018_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) ,
forall (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : (ProductTableProgress input table n pieces endpoint)) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  ((( &( "factor" ) )) # Ptr |->_)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1018_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) ,
forall (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : (ProductTableProgress input table n pieces endpoint)) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  ((( &( "factor" ) )) # Ptr |->_)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (41 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 41) ”

noncomputable def P1018_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) ,
forall (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : (ProductTableProgress input table n pieces endpoint)) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  ((( &( "factor" ) )) # Ptr |->_)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (40 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 40) ”

noncomputable def P1018_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (factor : Int) (cut : Int) (s : Int) (out : (List Int)) ,
forall (PreH1 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) out)) (PreH2 : ((@Forall Int) ((GE.ge (α := Int)) (9)) out)) (PreH3 : ((BigValue (out)) = (Z.rem ((10 * (BigValue (acc))) + ((Znth s input (0 : Int)) * (BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))))) (Z.pow (10) (40))))) (PreH4 : (s < endpoint)) (PreH5 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH6 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH7 : (6 <= n)) (PreH8 : (n <= 40)) (PreH9 : (1 <= k)) (PreH10 : (k <= 6)) (PreH11 : (k < n)) (PreH12 : (1 <= pieces)) (PreH13 : (pieces <= (k + 1))) (PreH14 : (pieces <= endpoint)) (PreH15 : (endpoint <= n)) (PreH16 : ((pieces - 1) <= cut)) (PreH17 : (cut < endpoint)) (PreH18 : (cut <= s)) (PreH19 : (s <= endpoint)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH28 : (ProductTableProgress input table n pieces endpoint)) (PreH29 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH30 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s))))) ,
  (intArray.full candidate 40 out)
  ** (intArray.full factor 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((s + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + 1)) ”

noncomputable def P1018_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (factor : Int) (cut : Int) (s : Int) (out : (List Int)) ,
forall (PreH1 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) out)) (PreH2 : ((@Forall Int) ((GE.ge (α := Int)) (9)) out)) (PreH3 : ((BigValue (out)) = (Z.rem ((10 * (BigValue (acc))) + ((Znth s input (0 : Int)) * (BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))))) (Z.pow (10) (40))))) (PreH4 : (s < endpoint)) (PreH5 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH6 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH7 : (6 <= n)) (PreH8 : (n <= 40)) (PreH9 : (1 <= k)) (PreH10 : (k <= 6)) (PreH11 : (k < n)) (PreH12 : (1 <= pieces)) (PreH13 : (pieces <= (k + 1))) (PreH14 : (pieces <= endpoint)) (PreH15 : (endpoint <= n)) (PreH16 : ((pieces - 1) <= cut)) (PreH17 : (cut < endpoint)) (PreH18 : (cut <= s)) (PreH19 : (s <= endpoint)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH28 : (ProductTableProgress input table n pieces endpoint)) (PreH29 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH30 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s))))) ,
  (intArray.full candidate 40 out)
  ** (intArray.full factor 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1018_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval = (0 : Int))) ,
  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  “ False ”

noncomputable def P1018_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ((BigValue (acc)) <= (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval ≠ (0 : Int))) ,
  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  “ False ”

noncomputable def P1018_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval ≠ (0 : Int))) ,
  (intArray.full best 40 acc)
  ** (intArray.full candidate 40 acc)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((cut + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cut + 1)) ”

noncomputable def P1018_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval ≠ (0 : Int))) ,
  (intArray.full best 40 acc)
  ** (intArray.full candidate 40 acc)
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1018_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ((BigValue (acc)) <= (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval = (0 : Int))) ,
  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((cut + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cut + 1)) ”

noncomputable def P1018_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ((BigValue (acc)) <= (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval = (0 : Int))) ,
  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1018_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) ,
forall (PreH1 : (cut >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : (ProductTableProgress input table n pieces endpoint)) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((endpoint + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (endpoint + 1)) ”

noncomputable def P1018_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) ,
forall (PreH1 : (cut >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : (ProductTableProgress input table n pieces endpoint)) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1018_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((pieces + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pieces + 1)) ”

noncomputable def P1018_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1018_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH8 : (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))))) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table)))
  ** (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table)))
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (((((k + 1) * 41) + n) * 40) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((k + 1) * 41) + n) * 40)) ”

noncomputable def P1018_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH8 : (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))))) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table)))
  ** (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table)))
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((((k + 1) * 41) + n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((k + 1) * 41) + n)) ”

noncomputable def P1018_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH8 : (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))))) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table)))
  ** (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table)))
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (((k + 1) * 41) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((k + 1) * 41)) ”

noncomputable def P1018_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH8 : (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))))) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table)))
  ** (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table)))
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def P1018_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH8 : (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))))) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table)))
  ** (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table)))
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P1018_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH8 : (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))))) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table)))
  ** (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table)))
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (41 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 41) ”

noncomputable def P1018_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH8 : (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))))) ,
  ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table)))
  ** (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table)))
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (40 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 40) ”

noncomputable def P1018_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  (intArray.full digits n input)
  ** (intArray.full_shape dp 13120)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  EX table : (List Int),
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 13120) ” &&
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (table))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ”
  &&  (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
) ∨
(
forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (candidate : Int) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  (intArray.full_shape dp 13120)
  ** (intArray.full_shape candidate 40)
|--
  EX table : (List Int),
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 13120) ” &&
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (table))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ”
  &&  (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
)

noncomputable def P1018_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t < ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  (intArray.full dp 13120 ((@replace_Znth Int) (t) ((0 : Int)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  EX table_2 : (List Int),
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) <= 13120) ” &&
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((t + 1)) (table_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ”
  &&  (intArray.full digits n input)
  ** (intArray.full dp 13120 table_2)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
) ∨
(
forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t < ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  TT && emp 
|--
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((t + 1)) (((@replace_Znth Int) (t) ((0 : Int)) (table))))) ”
  &&  emp
)

noncomputable def P1018_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t < ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((t + 1)) (((@replace_Znth Int) (t) ((0 : Int)) (table)))))

noncomputable def P1018_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t >= ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  (intArray.full dp 13120 ((@replace_Znth Int) ((0 : Int)) (1) (table)))
  ** (intArray.full digits n input)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  EX table_2 : (List Int),
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (k + 2)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ (ProductTableProgress input table_2 n 1 (0 : Int)) ” &&
  “ ((1 <= (k + 1)) -> ((BigValue (((@sublist Int) (((1 * 41) * 40)) ((((1 * 41) * 40) + 40)) (table_2)))) = (0 : Int))) ”
  &&  (intArray.full digits n input)
  ** (intArray.full dp 13120 table_2)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
) ∨
(
forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t >= ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  TT && emp 
|--
  “ ((1 <= (k + 1)) -> ((BigValue (((@sublist Int) (((1 * 41) * 40)) ((((1 * 41) * 40) + 40)) (((@replace_Znth Int) ((0 : Int)) (1) (table)))))) = (0 : Int))) ” &&
  “ (ProductTableProgress input ((@replace_Znth Int) ((0 : Int)) (1) (table)) n 1 (0 : Int)) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@replace_Znth Int) ((0 : Int)) (1) (table))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) (1) (table))) ”
  &&  emp
)

noncomputable def P1018_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t >= ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  ((1 <= (k + 1)) -> ((BigValue (((@sublist Int) (((1 * 41) * 40)) ((((1 * 41) * 40) + 40)) (((@replace_Znth Int) ((0 : Int)) (1) (table)))))) = (0 : Int)))

noncomputable def P1018_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t >= ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  (ProductTableProgress input ((@replace_Znth Int) ((0 : Int)) (1) (table)) n 1 (0 : Int))

noncomputable def P1018_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t >= ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@replace_Znth Int) ((0 : Int)) (1) (table)))

noncomputable def P1018_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t >= ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) ((0 : Int)) (1) (table)))

noncomputable def P1018_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) ,
forall (PreH1 : (pieces <= (k + 1))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 2))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH13 : (ProductTableProgress input table n pieces (0 : Int))) (PreH14 : ((pieces <= (k + 1)) -> ((BigValue (((@sublist Int) (((pieces * 41) * 40)) ((((pieces * 41) * 40) + 40)) (table)))) = (0 : Int)))) ,
  (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  EX table_2 : (List Int),
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= pieces) ” &&
  “ (pieces <= (n + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ (ProductTableProgress input table_2 n pieces pieces) ” &&
  “ ((pieces <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + pieces) * 40)) (((((pieces * 41) + pieces) * 40) + 40)) (table_2)))) = (0 : Int))) ”
  &&  (intArray.full digits n input)
  ** (intArray.full dp 13120 table_2)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
) ∨
(
forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (pieces : Int) ,
forall (PreH1 : (pieces <= (k + 1))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 2))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH13 : (ProductTableProgress input table n pieces (0 : Int))) (PreH14 : ((pieces <= (k + 1)) -> ((BigValue (((@sublist Int) (((pieces * 41) * 40)) ((((pieces * 41) * 40) + 40)) (table)))) = (0 : Int)))) ,
  TT && emp 
|--
  “ ((pieces <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + pieces) * 40)) (((((pieces * 41) + pieces) * 40) + 40)) (table)))) = (0 : Int))) ” &&
  “ (ProductTableProgress input table n pieces pieces) ”
  &&  emp
)

noncomputable def P1018_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (pieces : Int) ,
forall (PreH1 : (pieces <= (k + 1))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 2))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH13 : (ProductTableProgress input table n pieces (0 : Int))) (PreH14 : ((pieces <= (k + 1)) -> ((BigValue (((@sublist Int) (((pieces * 41) * 40)) ((((pieces * 41) * 40) + 40)) (table)))) = (0 : Int)))) ,
  ((pieces <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + pieces) * 40)) (((((pieces * 41) + pieces) * 40) + 40)) (table)))) = (0 : Int)))

noncomputable def P1018_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (pieces : Int) ,
forall (PreH1 : (pieces <= (k + 1))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 2))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH13 : (ProductTableProgress input table n pieces (0 : Int))) (PreH14 : ((pieces <= (k + 1)) -> ((BigValue (((@sublist Int) (((pieces * 41) * 40)) ((((pieces * 41) * 40) + 40)) (table)))) = (0 : Int)))) ,
  (ProductTableProgress input table n pieces pieces)

noncomputable def P1018_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  EX table_2 : (List Int),
  “ ((dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))) = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= (pieces - 1)) ” &&
  “ ((pieces - 1) <= endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ (ProductTableProgress input table_2 n pieces endpoint) ” &&
  “ (CutMaximum input table_2 pieces endpoint (pieces - 1) (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table_2))))) ”
  &&  (intArray.full digits n input)
  ** (intArray.full dp 13120 table_2)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
) ∨
(
forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  TT && emp 
|--
  “ (CutMaximum input table pieces endpoint (pieces - 1) (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ”
  &&  emp
)

noncomputable def P1018_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  (CutMaximum input table pieces endpoint (pieces - 1) (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))

noncomputable def P1018_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) (out : (List Int)) ,
forall (PreH1 : ((@Forall Int) ( Eq  ((0 : Int))) out)) (PreH2 : (cut < endpoint)) (PreH3 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH4 : (6 <= n)) (PreH5 : (n <= 40)) (PreH6 : (1 <= k)) (PreH7 : (k <= 6)) (PreH8 : (k < n)) (PreH9 : (1 <= pieces)) (PreH10 : (pieces <= (k + 1))) (PreH11 : (pieces <= endpoint)) (PreH12 : (endpoint <= n)) (PreH13 : ((pieces - 1) <= cut)) (PreH14 : (cut <= endpoint)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH19 : (ProductTableProgress input table n pieces endpoint)) (PreH20 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  (intArray.full candidate 40 out)
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full answer 40 initialAnswer)
|--
  EX table_2 : (List Int), EX acc : (List Int),
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ ((dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))) = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= cut) ” &&
  “ (cut < endpoint) ” &&
  “ (cut <= cut) ” &&
  “ (cut <= endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) acc) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table_2))) ” &&
  “ (ProductTableProgress input table_2 n pieces endpoint) ” &&
  “ (CutMaximum input table_2 pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table_2))))) ” &&
  “ ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table_2)))) * (DecimalSlice (input) (cut) (cut)))) ”
  &&  (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table_2)))
  ** (intArray.full (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table_2)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table_2)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full answer 40 initialAnswer)
) ∨
(
forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) (out : (List Int)) ,
forall (PreH1 : ((@Forall Int) ( Eq  ((0 : Int))) out)) (PreH2 : (cut < endpoint)) (PreH3 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH4 : (6 <= n)) (PreH5 : (n <= 40)) (PreH6 : (1 <= k)) (PreH7 : (k <= 6)) (PreH8 : (k < n)) (PreH9 : (1 <= pieces)) (PreH10 : (pieces <= (k + 1))) (PreH11 : (pieces <= endpoint)) (PreH12 : (endpoint <= n)) (PreH13 : ((pieces - 1) <= cut)) (PreH14 : (cut <= endpoint)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH19 : (ProductTableProgress input table n pieces endpoint)) (PreH20 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  (intArray.full dp 13120 table)
|--
  EX table_2 : (List Int),
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= cut) ” &&
  “ (cut < endpoint) ” &&
  “ (cut <= cut) ” &&
  “ (cut <= endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) out) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) out) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table_2))) ” &&
  “ (ProductTableProgress input table_2 n pieces endpoint) ” &&
  “ (CutMaximum input table_2 pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table_2))))) ” &&
  “ ((BigValue (out)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table_2)))) * (DecimalSlice (input) (cut) (cut)))) ”
  &&  (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table_2)))
  ** (intArray.full (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table_2)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table_2)))
)

noncomputable def P1018_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (factor : Int) (cut : Int) (s : Int) (out : (List Int)) ,
forall (PreH1 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) out)) (PreH2 : ((@Forall Int) ((GE.ge (α := Int)) (9)) out)) (PreH3 : ((BigValue (out)) = (Z.rem ((10 * (BigValue (acc))) + ((Znth s input (0 : Int)) * (BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))))) (Z.pow (10) (40))))) (PreH4 : (s < endpoint)) (PreH5 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH6 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH7 : (6 <= n)) (PreH8 : (n <= 40)) (PreH9 : (1 <= k)) (PreH10 : (k <= 6)) (PreH11 : (k < n)) (PreH12 : (1 <= pieces)) (PreH13 : (pieces <= (k + 1))) (PreH14 : (pieces <= endpoint)) (PreH15 : (endpoint <= n)) (PreH16 : ((pieces - 1) <= cut)) (PreH17 : (cut < endpoint)) (PreH18 : (cut <= s)) (PreH19 : (s <= endpoint)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH28 : (ProductTableProgress input table n pieces endpoint)) (PreH29 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH30 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s))))) ,
  (intArray.full candidate 40 out)
  ** (intArray.full factor 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  EX table_2 : (List Int), EX acc_2 : (List Int),
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= cut) ” &&
  “ (cut < endpoint) ” &&
  “ (cut <= (s + 1)) ” &&
  “ ((s + 1) <= endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) acc_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table_2))) ” &&
  “ (ProductTableProgress input table_2 n pieces endpoint) ” &&
  “ (CutMaximum input table_2 pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table_2))))) ” &&
  “ ((BigValue (acc_2)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table_2)))) * (DecimalSlice (input) (cut) ((s + 1))))) ”
  &&  (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table_2)))
  ** (intArray.full factor 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table_2)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table_2)))
  ** (intArray.full candidate 40 acc_2)
  ** (intArray.full answer 40 initialAnswer)
) ∨
(
forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (table : (List Int)) (acc : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (factor : Int) (cut : Int) (s : Int) (out : (List Int)) ,
forall (PreH1 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) out)) (PreH2 : ((@Forall Int) ((GE.ge (α := Int)) (9)) out)) (PreH3 : ((BigValue (out)) = (Z.rem ((10 * (BigValue (acc))) + ((Znth s input (0 : Int)) * (BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))))) (Z.pow (10) (40))))) (PreH4 : (s < endpoint)) (PreH5 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH6 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH7 : (6 <= n)) (PreH8 : (n <= 40)) (PreH9 : (1 <= k)) (PreH10 : (k <= 6)) (PreH11 : (k < n)) (PreH12 : (1 <= pieces)) (PreH13 : (pieces <= (k + 1))) (PreH14 : (pieces <= endpoint)) (PreH15 : (endpoint <= n)) (PreH16 : ((pieces - 1) <= cut)) (PreH17 : (cut < endpoint)) (PreH18 : (cut <= s)) (PreH19 : (s <= endpoint)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH28 : (ProductTableProgress input table n pieces endpoint)) (PreH29 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH30 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s))))) ,
  TT && emp 
|--
  “ ((BigValue (out)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) ((s + 1))))) ”
  &&  emp
)

noncomputable def P1018_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (table : (List Int)) (acc : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (factor : Int) (cut : Int) (s : Int) (out : (List Int)) ,
forall (PreH1 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) out)) (PreH2 : ((@Forall Int) ((GE.ge (α := Int)) (9)) out)) (PreH3 : ((BigValue (out)) = (Z.rem ((10 * (BigValue (acc))) + ((Znth s input (0 : Int)) * (BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))))) (Z.pow (10) (40))))) (PreH4 : (s < endpoint)) (PreH5 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH6 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH7 : (6 <= n)) (PreH8 : (n <= 40)) (PreH9 : (1 <= k)) (PreH10 : (k <= 6)) (PreH11 : (k < n)) (PreH12 : (1 <= pieces)) (PreH13 : (pieces <= (k + 1))) (PreH14 : (pieces <= endpoint)) (PreH15 : (endpoint <= n)) (PreH16 : ((pieces - 1) <= cut)) (PreH17 : (cut < endpoint)) (PreH18 : (cut <= s)) (PreH19 : (s <= endpoint)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH28 : (ProductTableProgress input table n pieces endpoint)) (PreH29 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH30 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s))))) ,
  ((BigValue (out)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) ((s + 1)))))

noncomputable def P1018_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (factor : Int) (cut : Int) (s : Int) ,
forall (PreH1 : (s >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (6 <= n)) (PreH5 : (n <= 40)) (PreH6 : (1 <= k)) (PreH7 : (k <= 6)) (PreH8 : (k < n)) (PreH9 : (1 <= pieces)) (PreH10 : (pieces <= (k + 1))) (PreH11 : (pieces <= endpoint)) (PreH12 : (endpoint <= n)) (PreH13 : ((pieces - 1) <= cut)) (PreH14 : (cut < endpoint)) (PreH15 : (cut <= s)) (PreH16 : (s <= endpoint)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH25 : (ProductTableProgress input table n pieces endpoint)) (PreH26 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH27 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s))))) ,
  (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table)))
  ** (intArray.full factor 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full answer 40 initialAnswer)
|--
  EX table_2 : (List Int), EX acc_2 : (List Int),
  “ (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT)))) ” &&
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= cut) ” &&
  “ (cut < endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) acc_2) ” &&
  “ (ProductTableProgress input table_2 n pieces endpoint) ” &&
  “ (CutMaximum input table_2 pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table_2))))) ” &&
  “ ((BigValue (acc_2)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table_2)))) * (DecimalSlice (input) (cut) (endpoint)))) ”
  &&  (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table_2)))
  ** (intArray.full (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))) 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table_2)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table_2)))
  ** (intArray.full candidate 40 acc_2)
  ** (intArray.full answer 40 initialAnswer)
) ∨
(
forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (table : (List Int)) (acc : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (factor : Int) (cut : Int) (s : Int) ,
forall (PreH1 : (s >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (6 <= n)) (PreH5 : (n <= 40)) (PreH6 : (1 <= k)) (PreH7 : (k <= 6)) (PreH8 : (k < n)) (PreH9 : (1 <= pieces)) (PreH10 : (pieces <= (k + 1))) (PreH11 : (pieces <= endpoint)) (PreH12 : (endpoint <= n)) (PreH13 : ((pieces - 1) <= cut)) (PreH14 : (cut < endpoint)) (PreH15 : (cut <= s)) (PreH16 : (s <= endpoint)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH25 : (ProductTableProgress input table n pieces endpoint)) (PreH26 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH27 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s))))) ,
  (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table)))
  ** (intArray.full factor 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table)))
|--
  EX table_2 : (List Int),
  “ (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT)))) ” &&
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= cut) ” &&
  “ (cut < endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) acc) ” &&
  “ (ProductTableProgress input table_2 n pieces endpoint) ” &&
  “ (CutMaximum input table_2 pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table_2))))) ” &&
  “ ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table_2)))) * (DecimalSlice (input) (cut) (endpoint)))) ”
  &&  (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table_2)))
  ** (intArray.full (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))) 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table_2)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table_2)))
)

noncomputable def P1018_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ((BigValue (acc)) <= (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval = (0 : Int))) ,
  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (retval = (0 : Int)) ” &&
  “ ((BigValue (acc)) <= (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ” &&
  “ (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT)))) ” &&
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= cut) ” &&
  “ (cut < endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) acc) ” &&
  “ (ProductTableProgress input table n pieces endpoint) ” &&
  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ” &&
  “ ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint)))) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)

noncomputable def P1018_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval = (0 : Int))) ,
  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (retval = (0 : Int)) ” &&
  “ ((BigValue (acc)) <= (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ” &&
  “ (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT)))) ” &&
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= cut) ” &&
  “ (cut < endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) acc) ” &&
  “ (ProductTableProgress input table n pieces endpoint) ” &&
  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ” &&
  “ ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint)))) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)

noncomputable def P1018_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ((BigValue (acc)) <= (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval ≠ (0 : Int))) ,
  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (retval = 1) ” &&
  “ ((BigValue (acc)) > (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ” &&
  “ (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT)))) ” &&
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= cut) ” &&
  “ (cut < endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) acc) ” &&
  “ (ProductTableProgress input table n pieces endpoint) ” &&
  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ” &&
  “ ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint)))) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)

noncomputable def P1018_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval ≠ (0 : Int))) ,
  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (retval = 1) ” &&
  “ ((BigValue (acc)) > (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ” &&
  “ (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT)))) ” &&
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= cut) ” &&
  “ (cut < endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) acc) ” &&
  “ (ProductTableProgress input table n pieces endpoint) ” &&
  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ” &&
  “ ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint)))) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)

noncomputable def P1018_entail_wit_11_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval ≠ (0 : Int))) ,
  (intArray.full best 40 acc)
  ** (intArray.full candidate 40 acc)
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  EX table_2 : (List Int),
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= (cut + 1)) ” &&
  “ ((cut + 1) <= endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ (ProductTableProgress input table_2 n pieces endpoint) ” &&
  “ (CutMaximum input table_2 pieces endpoint (cut + 1) (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table_2))))) ”
  &&  (intArray.full digits n input)
  ** (intArray.full dp 13120 table_2)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
) ∨
(
forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (candidate : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval ≠ (0 : Int))) ,
  (intArray.full best 40 acc)
  ** (intArray.full candidate 40 acc)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
|--
  EX table_2 : (List Int),
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= (cut + 1)) ” &&
  “ ((cut + 1) <= endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ (ProductTableProgress input table_2 n pieces endpoint) ” &&
  “ (CutMaximum input table_2 pieces endpoint (cut + 1) (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table_2))))) ”
  &&  (intArray.full dp 13120 table_2)
  ** (intArray.full_shape candidate 40)
)

noncomputable def P1018_entail_wit_11_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ((BigValue (acc)) <= (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval = (0 : Int))) ,
  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  EX table_2 : (List Int),
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= (cut + 1)) ” &&
  “ ((cut + 1) <= endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ (ProductTableProgress input table_2 n pieces endpoint) ” &&
  “ (CutMaximum input table_2 pieces endpoint (cut + 1) (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table_2))))) ”
  &&  (intArray.full digits n input)
  ** (intArray.full dp 13120 table_2)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
) ∨
(
forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (candidate : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ((BigValue (acc)) <= (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval = (0 : Int))) ,
  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
|--
  EX table_2 : (List Int),
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= (cut + 1)) ” &&
  “ ((cut + 1) <= endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ (ProductTableProgress input table_2 n pieces endpoint) ” &&
  “ (CutMaximum input table_2 pieces endpoint (cut + 1) (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table_2))))) ”
  &&  (intArray.full dp 13120 table_2)
  ** (intArray.full_shape candidate 40)
)

noncomputable def P1018_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) ,
forall (PreH1 : (cut >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : (ProductTableProgress input table n pieces endpoint)) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  EX table_2 : (List Int),
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= (endpoint + 1)) ” &&
  “ ((endpoint + 1) <= (n + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ (ProductTableProgress input table_2 n pieces (endpoint + 1)) ” &&
  “ (((endpoint + 1) <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + (endpoint + 1)) * 40)) (((((pieces * 41) + (endpoint + 1)) * 40) + 40)) (table_2)))) = (0 : Int))) ”
  &&  (intArray.full digits n input)
  ** (intArray.full dp 13120 table_2)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
) ∨
(
forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) ,
forall (PreH1 : (cut >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : (ProductTableProgress input table n pieces endpoint)) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  TT && emp 
|--
  “ (((endpoint + 1) <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + (endpoint + 1)) * 40)) (((((pieces * 41) + (endpoint + 1)) * 40) + 40)) (table)))) = (0 : Int))) ” &&
  “ (ProductTableProgress input table n pieces (endpoint + 1)) ”
  &&  emp
)

noncomputable def P1018_entail_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) ,
forall (PreH1 : (cut >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : (ProductTableProgress input table n pieces endpoint)) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  (((endpoint + 1) <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + (endpoint + 1)) * 40)) (((((pieces * 41) + (endpoint + 1)) * 40) + 40)) (table)))) = (0 : Int)))

noncomputable def P1018_entail_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) ,
forall (PreH1 : (cut >= endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : (ProductTableProgress input table n pieces endpoint)) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  (ProductTableProgress input table n pieces (endpoint + 1))

noncomputable def P1018_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  EX table_2 : (List Int),
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= (pieces + 1)) ” &&
  “ ((pieces + 1) <= (k + 2)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ (ProductTableProgress input table_2 n (pieces + 1) (0 : Int)) ” &&
  “ (((pieces + 1) <= (k + 1)) -> ((BigValue (((@sublist Int) ((((pieces + 1) * 41) * 40)) (((((pieces + 1) * 41) * 40) + 40)) (table_2)))) = (0 : Int))) ”
  &&  (intArray.full digits n input)
  ** (intArray.full dp 13120 table_2)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
) ∨
(
forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  TT && emp 
|--
  “ (((pieces + 1) <= (k + 1)) -> ((BigValue (((@sublist Int) ((((pieces + 1) * 41) * 40)) (((((pieces + 1) * 41) * 40) + 40)) (table)))) = (0 : Int))) ” &&
  “ (ProductTableProgress input table n (pieces + 1) (0 : Int)) ”
  &&  emp
)

noncomputable def P1018_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  (((pieces + 1) <= (k + 1)) -> ((BigValue (((@sublist Int) ((((pieces + 1) * 41) * 40)) (((((pieces + 1) * 41) * 40) + 40)) (table)))) = (0 : Int)))

noncomputable def P1018_entail_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (table : (List Int)) (pieces : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 1))) (PreH9 : (pieces <= endpoint)) (PreH10 : (endpoint <= (n + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH15 : (ProductTableProgress input table n pieces endpoint)) (PreH16 : ((endpoint <= n) -> ((BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))) = (0 : Int)))) ,
  (ProductTableProgress input table n (pieces + 1) (0 : Int))

noncomputable def P1018_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (pieces : Int) ,
forall (PreH1 : (pieces > (k + 1))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 2))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH13 : (ProductTableProgress input table n pieces (0 : Int))) (PreH14 : ((pieces <= (k + 1)) -> ((BigValue (((@sublist Int) (((pieces * 41) * 40)) ((((pieces * 41) * 40) + 40)) (table)))) = (0 : Int)))) ,
  (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  EX table_2 : (List Int),
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table_2))))) ”
  &&  (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table_2)))
  ** (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table_2)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table_2)))
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
) ∨
(
forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (candidate : Int) (table : (List Int)) (pieces : Int) ,
forall (PreH1 : (pieces > (k + 1))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : (1 <= pieces)) (PreH8 : (pieces <= (k + 2))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH13 : (ProductTableProgress input table n pieces (0 : Int))) (PreH14 : ((pieces <= (k + 1)) -> ((BigValue (((@sublist Int) (((pieces * 41) * 40)) ((((pieces * 41) * 40) + 40)) (table)))) = (0 : Int)))) ,
  (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
|--
  EX table_2 : (List Int),
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table_2) ” &&
  “ (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table_2))))) ”
  &&  (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table_2)))
  ** (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table_2)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table_2)))
  ** (intArray.full_shape candidate 40)
)

noncomputable def P1018_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH8 : (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))))) ,
  (intArray.full answer 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table)))
  ** (intArray.full_shape candidate 40)
|--
  EX out : (List Int),
  “ (MaximumProduct input (k + 1) n (BigValue (out))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) out) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) out) ”
  &&  (intArray.full digits n input)
  ** (intArray.full_shape dp 13120)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 out)
) ∨
(
forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (candidate : Int) (table : (List Int)) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH8 : (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))))) ,
  (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table)))
  ** (intArray.full_shape candidate 40)
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table))) ”
  &&  (intArray.full_shape dp 13120)
  ** (intArray.full_shape candidate 40)
)

noncomputable def P1018_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (candidate : Int) (table : (List Int)) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH8 : (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))))) ,
  (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table)))
  ** (intArray.full_shape candidate 40)
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table))) ”

noncomputable def P1018_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (candidate : Int) (table : (List Int)) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH8 : (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))))) ,
  (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table)))
  ** (intArray.full_shape candidate 40)
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table))) ”

noncomputable def P1018_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (k : Int) (dp : Int) (candidate : Int) (table : (List Int)) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH8 : (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))))) ,
  (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table)))
  ** (intArray.full_shape candidate 40)
|--
  (intArray.full_shape dp 13120)
  ** (intArray.full_shape candidate 40)

noncomputable def P1018_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t < ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (t < ((8 * 41) * 40)) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t <= 13120) ” &&
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ”
  &&  (((dp + (t * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dp t (0 : Int) 13120 table)
  ** (intArray.full digits n input)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)

noncomputable def P1018_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (t : Int) ,
forall (PreH1 : (t >= ((8 * 41) * 40))) (PreH2 : (6 <= n)) (PreH3 : (n <= 40)) (PreH4 : (1 <= k)) (PreH5 : (k <= 6)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= t)) (PreH8 : (t <= 13120)) (PreH9 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) ,
  (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (t >= ((8 * 41) * 40)) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t <= 13120) ” &&
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (t) (table))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ”
  &&  (((dp + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dp (0 : Int) (0 : Int) 13120 table)
  ** (intArray.full digits n input)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)

noncomputable def P1018_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (cut : Int) ,
forall (PreH1 : (cut < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut <= endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : (ProductTableProgress input table n pieces endpoint)) (PreH19 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) ,
  (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (cut < endpoint) ” &&
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= cut) ” &&
  “ (cut <= endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table) ” &&
  “ (ProductTableProgress input table n pieces endpoint) ” &&
  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ”
  &&  (intArray.full_shape candidate 40)
  ** (intArray.full digits n input)
  ** (intArray.full dp 13120 table)
  ** (intArray.full answer 40 initialAnswer)

noncomputable def P1018_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (factor : Int) (cut : Int) (s : Int) ,
forall (PreH1 : (s < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (6 <= n)) (PreH5 : (n <= 40)) (PreH6 : (1 <= k)) (PreH7 : (k <= 6)) (PreH8 : (k < n)) (PreH9 : (1 <= pieces)) (PreH10 : (pieces <= (k + 1))) (PreH11 : (pieces <= endpoint)) (PreH12 : (endpoint <= n)) (PreH13 : ((pieces - 1) <= cut)) (PreH14 : (cut < endpoint)) (PreH15 : (cut <= s)) (PreH16 : (s <= endpoint)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH25 : (ProductTableProgress input table n pieces endpoint)) (PreH26 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH27 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s))))) ,
  (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table)))
  ** (intArray.full factor 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (s < endpoint) ” &&
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= cut) ” &&
  “ (cut < endpoint) ” &&
  “ (cut <= s) ” &&
  “ (s <= endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) acc) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table))) ” &&
  “ (ProductTableProgress input table n pieces endpoint) ” &&
  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ” &&
  “ ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s)))) ”
  &&  (((digits + (s * sizeof(INT)))) # Int |-> ((Znth s input (0 : Int))))
  ** (intArray.missing_i digits s (0 : Int) n input)
  ** (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table)))
  ** (intArray.full factor 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full answer 40 initialAnswer)

noncomputable def P1018_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (factor : Int) (cut : Int) (s : Int) ,
forall (PreH1 : (s < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (6 <= n)) (PreH5 : (n <= 40)) (PreH6 : (1 <= k)) (PreH7 : (k <= 6)) (PreH8 : (k < n)) (PreH9 : (1 <= pieces)) (PreH10 : (pieces <= (k + 1))) (PreH11 : (pieces <= endpoint)) (PreH12 : (endpoint <= n)) (PreH13 : ((pieces - 1) <= cut)) (PreH14 : (cut < endpoint)) (PreH15 : (cut <= s)) (PreH16 : (s <= endpoint)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH25 : (ProductTableProgress input table n pieces endpoint)) (PreH26 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH27 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s))))) ,
  (intArray.full digits n input)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table)))
  ** (intArray.full factor 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((Znth s input (0 : Int)) <= 9) ” &&
  “ ((0 : Int) <= (Znth s input (0 : Int))) ”
) ∨
(
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (factor : Int) (cut : Int) (s : Int) ,
forall (PreH1 : (s <= INT_MAX)) (PreH2 : (cut <= INT_MAX)) (PreH3 : (endpoint <= INT_MAX)) (PreH4 : (pieces <= INT_MAX)) (PreH5 : (k <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (s >= INT_MIN)) (PreH8 : (cut >= INT_MIN)) (PreH9 : (endpoint >= INT_MIN)) (PreH10 : (pieces >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (s < endpoint)) (PreH14 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH15 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH16 : (6 <= n)) (PreH17 : (n <= 40)) (PreH18 : (1 <= k)) (PreH19 : (k <= 6)) (PreH20 : (k < n)) (PreH21 : (1 <= pieces)) (PreH22 : (pieces <= (k + 1))) (PreH23 : (pieces <= endpoint)) (PreH24 : (endpoint <= n)) (PreH25 : ((pieces - 1) <= cut)) (PreH26 : (cut < endpoint)) (PreH27 : (cut <= s)) (PreH28 : (s <= endpoint)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH37 : (ProductTableProgress input table n pieces endpoint)) (PreH38 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH39 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s))))) ,
  (intArray.full digits n input)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table)))
  ** (intArray.full factor 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((0 : Int) <= (Znth s input (0 : Int))) ” &&
  “ ((Znth s input (0 : Int)) <= 9) ”
)

noncomputable def P1018_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (factor : Int) (cut : Int) (s : Int) ,
forall (PreH1 : (s <= INT_MAX)) (PreH2 : (cut <= INT_MAX)) (PreH3 : (endpoint <= INT_MAX)) (PreH4 : (pieces <= INT_MAX)) (PreH5 : (k <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (s >= INT_MIN)) (PreH8 : (cut >= INT_MIN)) (PreH9 : (endpoint >= INT_MIN)) (PreH10 : (pieces >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (s < endpoint)) (PreH14 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH15 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH16 : (6 <= n)) (PreH17 : (n <= 40)) (PreH18 : (1 <= k)) (PreH19 : (k <= 6)) (PreH20 : (k < n)) (PreH21 : (1 <= pieces)) (PreH22 : (pieces <= (k + 1))) (PreH23 : (pieces <= endpoint)) (PreH24 : (endpoint <= n)) (PreH25 : ((pieces - 1) <= cut)) (PreH26 : (cut < endpoint)) (PreH27 : (cut <= s)) (PreH28 : (s <= endpoint)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH37 : (ProductTableProgress input table n pieces endpoint)) (PreH38 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH39 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s))))) ,
  (intArray.full digits n input)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table)))
  ** (intArray.full factor 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((0 : Int) <= (Znth s input (0 : Int))) ”

noncomputable def P1018_partial_solve_wit_5_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (factor : Int) (cut : Int) (s : Int) ,
forall (PreH1 : (s <= INT_MAX)) (PreH2 : (cut <= INT_MAX)) (PreH3 : (endpoint <= INT_MAX)) (PreH4 : (pieces <= INT_MAX)) (PreH5 : (k <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (s >= INT_MIN)) (PreH8 : (cut >= INT_MIN)) (PreH9 : (endpoint >= INT_MIN)) (PreH10 : (pieces >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (s < endpoint)) (PreH14 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH15 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH16 : (6 <= n)) (PreH17 : (n <= 40)) (PreH18 : (1 <= k)) (PreH19 : (k <= 6)) (PreH20 : (k < n)) (PreH21 : (1 <= pieces)) (PreH22 : (pieces <= (k + 1))) (PreH23 : (pieces <= endpoint)) (PreH24 : (endpoint <= n)) (PreH25 : ((pieces - 1) <= cut)) (PreH26 : (cut < endpoint)) (PreH27 : (cut <= s)) (PreH28 : (s <= endpoint)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH37 : (ProductTableProgress input table n pieces endpoint)) (PreH38 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH39 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s))))) ,
  (intArray.full digits n input)
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table)))
  ** (intArray.full factor 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((Znth s input (0 : Int)) <= 9) ”

noncomputable def P1018_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (best : Int) (pieces : Int) (endpoint : Int) (factor : Int) (cut : Int) (s : Int) ,
forall (PreH1 : (s < endpoint)) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (6 <= n)) (PreH5 : (n <= 40)) (PreH6 : (1 <= k)) (PreH7 : (k <= 6)) (PreH8 : (k < n)) (PreH9 : (1 <= pieces)) (PreH10 : (pieces <= (k + 1))) (PreH11 : (pieces <= endpoint)) (PreH12 : (endpoint <= n)) (PreH13 : ((pieces - 1) <= cut)) (PreH14 : (cut < endpoint)) (PreH15 : (cut <= s)) (PreH16 : (s <= endpoint)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) (PreH25 : (ProductTableProgress input table n pieces endpoint)) (PreH26 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH27 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s))))) ,
  (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table)))
  ** (intArray.full factor 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((0 : Int) <= (Znth s input (0 : Int))) ” &&
  “ ((Znth s input (0 : Int)) <= 9) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) acc) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table))) ” &&
  “ (s < endpoint) ” &&
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= cut) ” &&
  “ (cut < endpoint) ” &&
  “ (cut <= s) ” &&
  “ (s <= endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) acc) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table))) ” &&
  “ (ProductTableProgress input table n pieces endpoint) ” &&
  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ” &&
  “ ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (s)))) ”
  &&  (intArray.full candidate 40 acc)
  ** (intArray.full factor 40 ((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((pieces - 1) * 41) + cut) * 40) ((@sublist Int) ((0 : Int)) (((((pieces - 1) * 41) + cut) * 40)) (table)))
  ** (intArray.seg dp (((((pieces - 1) * 41) + cut) * 40) + 40) 13120 ((@sublist Int) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)

noncomputable def P1018_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  P1018_partial_solve_wit_5_pure (programVariables := programVariables) -> P1018_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def P1018_partial_solve_wit_6_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) ,
forall (PreH1 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut < endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH20 : (ProductTableProgress input table n pieces endpoint)) (PreH21 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH22 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) ,
  ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.full (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))) 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))) ”
) ∨
(
forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (cut <= INT_MAX)) (PreH5 : (pieces <= INT_MAX)) (PreH6 : (endpoint >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (cut >= INT_MIN)) (PreH10 : (pieces >= INT_MIN)) (PreH11 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH12 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH13 : (6 <= n)) (PreH14 : (n <= 40)) (PreH15 : (1 <= k)) (PreH16 : (k <= 6)) (PreH17 : (k < n)) (PreH18 : (1 <= pieces)) (PreH19 : (pieces <= (k + 1))) (PreH20 : (pieces <= endpoint)) (PreH21 : (endpoint <= n)) (PreH22 : ((pieces - 1) <= cut)) (PreH23 : (cut < endpoint)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH30 : (ProductTableProgress input table n pieces endpoint)) (PreH31 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH32 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) ,
  ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.full (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))) 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))) ”
)

noncomputable def P1018_partial_solve_wit_6_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (cut <= INT_MAX)) (PreH5 : (pieces <= INT_MAX)) (PreH6 : (endpoint >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (cut >= INT_MIN)) (PreH10 : (pieces >= INT_MIN)) (PreH11 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH12 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH13 : (6 <= n)) (PreH14 : (n <= 40)) (PreH15 : (1 <= k)) (PreH16 : (k <= 6)) (PreH17 : (k < n)) (PreH18 : (1 <= pieces)) (PreH19 : (pieces <= (k + 1))) (PreH20 : (pieces <= endpoint)) (PreH21 : (endpoint <= n)) (PreH22 : ((pieces - 1) <= cut)) (PreH23 : (cut < endpoint)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH30 : (ProductTableProgress input table n pieces endpoint)) (PreH31 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH32 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) ,
  ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.full (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))) 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))) ”

noncomputable def P1018_partial_solve_wit_6_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) ,
forall (PreH1 : (endpoint <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (cut <= INT_MAX)) (PreH5 : (pieces <= INT_MAX)) (PreH6 : (endpoint >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (cut >= INT_MIN)) (PreH10 : (pieces >= INT_MIN)) (PreH11 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH12 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH13 : (6 <= n)) (PreH14 : (n <= 40)) (PreH15 : (1 <= k)) (PreH16 : (k <= 6)) (PreH17 : (k < n)) (PreH18 : (1 <= pieces)) (PreH19 : (pieces <= (k + 1))) (PreH20 : (pieces <= endpoint)) (PreH21 : (endpoint <= n)) (PreH22 : ((pieces - 1) <= cut)) (PreH23 : (cut < endpoint)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH30 : (ProductTableProgress input table n pieces endpoint)) (PreH31 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH32 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) ,
  ((( &( "factor" ) )) # Ptr |-> (factor))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "pieces" ) )) # Int |-> (pieces))
  ** ((( &( "cut" ) )) # Int |-> (cut))
  ** ((( &( "digits" ) )) # Ptr |-> (digits))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "candidate" ) )) # Ptr |-> (candidate))
  ** ((( &( "answer" ) )) # Ptr |-> (answer))
  ** ((( &( "best" ) )) # Ptr |-> (best))
  ** ((( &( "endpoint" ) )) # Int |-> (endpoint))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.full (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))) 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))) ”

noncomputable def P1018_partial_solve_wit_6_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) ,
forall (PreH1 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH2 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH3 : (6 <= n)) (PreH4 : (n <= 40)) (PreH5 : (1 <= k)) (PreH6 : (k <= 6)) (PreH7 : (k < n)) (PreH8 : (1 <= pieces)) (PreH9 : (pieces <= (k + 1))) (PreH10 : (pieces <= endpoint)) (PreH11 : (endpoint <= n)) (PreH12 : ((pieces - 1) <= cut)) (PreH13 : (cut < endpoint)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH20 : (ProductTableProgress input table n pieces endpoint)) (PreH21 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH22 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) ,
  (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.full (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))) 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) acc) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))) ” &&
  “ (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT)))) ” &&
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= cut) ” &&
  “ (cut < endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) acc) ” &&
  “ (ProductTableProgress input table n pieces endpoint) ” &&
  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ” &&
  “ ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint)))) ”
  &&  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)

noncomputable def P1018_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  P1018_partial_solve_wit_6_pure (programVariables := programVariables) -> P1018_partial_solve_wit_6_aux (programVariables := programVariables)

noncomputable def P1018_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) (acc : (List Int)) (factor : Int) (pieces : Int) (cut : Int) (best : Int) (endpoint : Int) (retval : Int) ,
forall (PreH1 : (retval = 1)) (PreH2 : ((BigValue (acc)) > (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH3 : (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT))))) (PreH4 : (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT))))) (PreH5 : (6 <= n)) (PreH6 : (n <= 40)) (PreH7 : (1 <= k)) (PreH8 : (k <= 6)) (PreH9 : (k < n)) (PreH10 : (1 <= pieces)) (PreH11 : (pieces <= (k + 1))) (PreH12 : (pieces <= endpoint)) (PreH13 : (endpoint <= n)) (PreH14 : ((pieces - 1) <= cut)) (PreH15 : (cut < endpoint)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) input)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) acc)) (PreH22 : (ProductTableProgress input table n pieces endpoint)) (PreH23 : (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))))) (PreH24 : ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint))))) (PreH25 : (retval ≠ (0 : Int))) ,
  (intArray.full candidate 40 acc)
  ** (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (retval = 1) ” &&
  “ ((BigValue (acc)) > (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ” &&
  “ (factor = (dp + (((((pieces - 1) * 41) + cut) * 40) * sizeof(INT)))) ” &&
  “ (best = (dp + ((((pieces * 41) + endpoint) * 40) * sizeof(INT)))) ” &&
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ (1 <= pieces) ” &&
  “ (pieces <= (k + 1)) ” &&
  “ (pieces <= endpoint) ” &&
  “ (endpoint <= n) ” &&
  “ ((pieces - 1) <= cut) ” &&
  “ (cut < endpoint) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) acc) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) acc) ” &&
  “ (ProductTableProgress input table n pieces endpoint) ” &&
  “ (CutMaximum input table pieces endpoint cut (BigValue (((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table))))) ” &&
  “ ((BigValue (acc)) = ((BigValue (((@sublist Int) (((((pieces - 1) * 41) + cut) * 40)) ((((((pieces - 1) * 41) + cut) * 40) + 40)) (table)))) * (DecimalSlice (input) (cut) (endpoint)))) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full best 40 ((@sublist Int) ((((pieces * 41) + endpoint) * 40)) (((((pieces * 41) + endpoint) * 40) + 40)) (table)))
  ** (intArray.full candidate 40 acc)
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) (((pieces * 41) + endpoint) * 40) ((@sublist Int) ((0 : Int)) ((((pieces * 41) + endpoint) * 40)) (table)))
  ** (intArray.seg dp ((((pieces * 41) + endpoint) * 40) + 40) 13120 ((@sublist Int) (((((pieces * 41) + endpoint) * 40) + 40)) (13120) (table)))
  ** (intArray.full answer 40 initialAnswer)

noncomputable def P1018_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (initialAnswer : (List Int)) (digits : Int) (n : Int) (k : Int) (dp : Int) (candidate : Int) (answer : Int) (table : (List Int)) ,
forall (PreH1 : (6 <= n)) (PreH2 : (n <= 40)) (PreH3 : (1 <= k)) (PreH4 : (k <= 6)) (PreH5 : (k < n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (9)) table)) (PreH8 : (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))))) ,
  (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table)))
  ** (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table)))
  ** (intArray.full_shape candidate 40)
  ** (intArray.full answer 40 initialAnswer)
|--
  “ (6 <= n) ” &&
  “ (n <= 40) ” &&
  “ (1 <= k) ” &&
  “ (k <= 6) ” &&
  “ (k < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) table) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) table) ” &&
  “ (MaximumProduct input (k + 1) n (BigValue (((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table))))) ”
  &&  (intArray.full answer 40 initialAnswer)
  ** (intArray.full (dp + (((((k + 1) * 41) + n) * 40) * sizeof(INT))) 40 ((@sublist Int) (((((k + 1) * 41) + n) * 40)) ((((((k + 1) * 41) + n) * 40) + 40)) (table)))
  ** (intArray.full digits n input)
  ** (intArray.seg dp (0 : Int) ((((k + 1) * 41) + n) * 40) ((@sublist Int) ((0 : Int)) (((((k + 1) * 41) + n) * 40)) (table)))
  ** (intArray.seg dp (((((k + 1) * 41) + n) * 40) + 40) 13120 ((@sublist Int) ((((((k + 1) * 41) + n) * 40) + 40)) (13120) (table)))
  ** (intArray.full_shape candidate 40)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_clear_big_safety_wit_1 : clear_big_safety_wit_1 (programVariables := programVariables)
  proof_of_clear_big_safety_wit_2 : clear_big_safety_wit_2 (programVariables := programVariables)
  proof_of_clear_big_safety_wit_3 : clear_big_safety_wit_3 (programVariables := programVariables)
  proof_of_clear_big_safety_wit_4 : clear_big_safety_wit_4 (programVariables := programVariables)
  proof_of_clear_big_safety_wit_5 : clear_big_safety_wit_5 (programVariables := programVariables)
  proof_of_clear_big_partial_solve_wit_1 : clear_big_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_copy_big_safety_wit_1 : copy_big_safety_wit_1 (programVariables := programVariables)
  proof_of_copy_big_safety_wit_2 : copy_big_safety_wit_2 (programVariables := programVariables)
  proof_of_copy_big_safety_wit_3 : copy_big_safety_wit_3 (programVariables := programVariables)
  proof_of_copy_big_safety_wit_4 : copy_big_safety_wit_4 (programVariables := programVariables)
  proof_of_copy_big_partial_solve_wit_1 : copy_big_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_copy_big_partial_solve_wit_2 : copy_big_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_append_product_safety_wit_1 : append_product_safety_wit_1 (programVariables := programVariables)
  proof_of_append_product_safety_wit_2 : append_product_safety_wit_2 (programVariables := programVariables)
  proof_of_append_product_safety_wit_3 : append_product_safety_wit_3 (programVariables := programVariables)
  proof_of_append_product_safety_wit_8 : append_product_safety_wit_8 (programVariables := programVariables)
  proof_of_append_product_safety_wit_9 : append_product_safety_wit_9 (programVariables := programVariables)
  proof_of_append_product_safety_wit_10 : append_product_safety_wit_10 (programVariables := programVariables)
  proof_of_append_product_safety_wit_11 : append_product_safety_wit_11 (programVariables := programVariables)
  proof_of_append_product_safety_wit_12 : append_product_safety_wit_12 (programVariables := programVariables)
  proof_of_append_product_safety_wit_13 : append_product_safety_wit_13 (programVariables := programVariables)
  proof_of_append_product_safety_wit_14 : append_product_safety_wit_14 (programVariables := programVariables)
  proof_of_append_product_partial_solve_wit_1 : append_product_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_append_product_partial_solve_wit_2 : append_product_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_append_product_partial_solve_wit_3 : append_product_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_greater_big_safety_wit_1 : greater_big_safety_wit_1 (programVariables := programVariables)
  proof_of_greater_big_safety_wit_2 : greater_big_safety_wit_2 (programVariables := programVariables)
  proof_of_greater_big_safety_wit_3 : greater_big_safety_wit_3 (programVariables := programVariables)
  proof_of_greater_big_safety_wit_4 : greater_big_safety_wit_4 (programVariables := programVariables)
  proof_of_greater_big_safety_wit_5 : greater_big_safety_wit_5 (programVariables := programVariables)
  proof_of_greater_big_safety_wit_6 : greater_big_safety_wit_6 (programVariables := programVariables)
  proof_of_greater_big_safety_wit_7 : greater_big_safety_wit_7 (programVariables := programVariables)
  proof_of_greater_big_partial_solve_wit_1 : greater_big_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_greater_big_partial_solve_wit_2 : greater_big_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_greater_big_partial_solve_wit_3 : greater_big_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_greater_big_partial_solve_wit_4 : greater_big_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_P1018_safety_wit_1 : P1018_safety_wit_1 (programVariables := programVariables)
  proof_of_P1018_safety_wit_2 : P1018_safety_wit_2 (programVariables := programVariables)
  proof_of_P1018_safety_wit_3 : P1018_safety_wit_3 (programVariables := programVariables)
  proof_of_P1018_safety_wit_4 : P1018_safety_wit_4 (programVariables := programVariables)
  proof_of_P1018_safety_wit_5 : P1018_safety_wit_5 (programVariables := programVariables)
  proof_of_P1018_safety_wit_6 : P1018_safety_wit_6 (programVariables := programVariables)
  proof_of_P1018_safety_wit_7 : P1018_safety_wit_7 (programVariables := programVariables)
  proof_of_P1018_safety_wit_8 : P1018_safety_wit_8 (programVariables := programVariables)
  proof_of_P1018_safety_wit_9 : P1018_safety_wit_9 (programVariables := programVariables)
  proof_of_P1018_safety_wit_10 : P1018_safety_wit_10 (programVariables := programVariables)
  proof_of_P1018_safety_wit_11 : P1018_safety_wit_11 (programVariables := programVariables)
  proof_of_P1018_safety_wit_12 : P1018_safety_wit_12 (programVariables := programVariables)
  proof_of_P1018_safety_wit_13 : P1018_safety_wit_13 (programVariables := programVariables)
  proof_of_P1018_safety_wit_14 : P1018_safety_wit_14 (programVariables := programVariables)
  proof_of_P1018_safety_wit_15 : P1018_safety_wit_15 (programVariables := programVariables)
  proof_of_P1018_safety_wit_16 : P1018_safety_wit_16 (programVariables := programVariables)
  proof_of_P1018_safety_wit_17 : P1018_safety_wit_17 (programVariables := programVariables)
  proof_of_P1018_safety_wit_18 : P1018_safety_wit_18 (programVariables := programVariables)
  proof_of_P1018_safety_wit_19 : P1018_safety_wit_19 (programVariables := programVariables)
  proof_of_P1018_safety_wit_20 : P1018_safety_wit_20 (programVariables := programVariables)
  proof_of_P1018_safety_wit_21 : P1018_safety_wit_21 (programVariables := programVariables)
  proof_of_P1018_safety_wit_22 : P1018_safety_wit_22 (programVariables := programVariables)
  proof_of_P1018_safety_wit_23 : P1018_safety_wit_23 (programVariables := programVariables)
  proof_of_P1018_safety_wit_24 : P1018_safety_wit_24 (programVariables := programVariables)
  proof_of_P1018_safety_wit_25 : P1018_safety_wit_25 (programVariables := programVariables)
  proof_of_P1018_safety_wit_26 : P1018_safety_wit_26 (programVariables := programVariables)
  proof_of_P1018_safety_wit_27 : P1018_safety_wit_27 (programVariables := programVariables)
  proof_of_P1018_safety_wit_28 : P1018_safety_wit_28 (programVariables := programVariables)
  proof_of_P1018_safety_wit_29 : P1018_safety_wit_29 (programVariables := programVariables)
  proof_of_P1018_safety_wit_30 : P1018_safety_wit_30 (programVariables := programVariables)
  proof_of_P1018_safety_wit_31 : P1018_safety_wit_31 (programVariables := programVariables)
  proof_of_P1018_safety_wit_32 : P1018_safety_wit_32 (programVariables := programVariables)
  proof_of_P1018_safety_wit_33 : P1018_safety_wit_33 (programVariables := programVariables)
  proof_of_P1018_safety_wit_34 : P1018_safety_wit_34 (programVariables := programVariables)
  proof_of_P1018_safety_wit_35 : P1018_safety_wit_35 (programVariables := programVariables)
  proof_of_P1018_safety_wit_36 : P1018_safety_wit_36 (programVariables := programVariables)
  proof_of_P1018_safety_wit_37 : P1018_safety_wit_37 (programVariables := programVariables)
  proof_of_P1018_safety_wit_38 : P1018_safety_wit_38 (programVariables := programVariables)
  proof_of_P1018_safety_wit_39 : P1018_safety_wit_39 (programVariables := programVariables)
  proof_of_P1018_safety_wit_40 : P1018_safety_wit_40 (programVariables := programVariables)
  proof_of_P1018_safety_wit_41 : P1018_safety_wit_41 (programVariables := programVariables)
  proof_of_P1018_safety_wit_42 : P1018_safety_wit_42 (programVariables := programVariables)
  proof_of_P1018_safety_wit_43 : P1018_safety_wit_43 (programVariables := programVariables)
  proof_of_P1018_safety_wit_44 : P1018_safety_wit_44 (programVariables := programVariables)
  proof_of_P1018_safety_wit_45 : P1018_safety_wit_45 (programVariables := programVariables)
  proof_of_P1018_safety_wit_46 : P1018_safety_wit_46 (programVariables := programVariables)
  proof_of_P1018_safety_wit_47 : P1018_safety_wit_47 (programVariables := programVariables)
  proof_of_P1018_entail_wit_9_1 : P1018_entail_wit_9_1 (programVariables := programVariables)
  proof_of_P1018_entail_wit_9_2 : P1018_entail_wit_9_2 (programVariables := programVariables)
  proof_of_P1018_entail_wit_10_1 : P1018_entail_wit_10_1 (programVariables := programVariables)
  proof_of_P1018_entail_wit_10_2 : P1018_entail_wit_10_2 (programVariables := programVariables)
  proof_of_P1018_partial_solve_wit_1 : P1018_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_P1018_partial_solve_wit_2 : P1018_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_P1018_partial_solve_wit_3 : P1018_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_P1018_partial_solve_wit_4 : P1018_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_P1018_partial_solve_wit_5 : P1018_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_P1018_partial_solve_wit_6 : P1018_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_P1018_partial_solve_wit_7 : P1018_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_P1018_partial_solve_wit_8 : P1018_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_clear_big_entail_wit_1 : clear_big_entail_wit_1 (programVariables := programVariables)
  proof_of_clear_big_entail_wit_2 : clear_big_entail_wit_2 (programVariables := programVariables)
  proof_of_clear_big_return_wit_1 : clear_big_return_wit_1 (programVariables := programVariables)
  proof_of_copy_big_entail_wit_1 : copy_big_entail_wit_1 (programVariables := programVariables)
  proof_of_copy_big_entail_wit_2 : copy_big_entail_wit_2 (programVariables := programVariables)
  proof_of_copy_big_return_wit_1 : copy_big_return_wit_1 (programVariables := programVariables)
  proof_of_append_product_safety_wit_4 : append_product_safety_wit_4 (programVariables := programVariables)
  proof_of_append_product_safety_wit_5 : append_product_safety_wit_5 (programVariables := programVariables)
  proof_of_append_product_safety_wit_6 : append_product_safety_wit_6 (programVariables := programVariables)
  proof_of_append_product_safety_wit_7 : append_product_safety_wit_7 (programVariables := programVariables)
  proof_of_append_product_entail_wit_1 : append_product_entail_wit_1 (programVariables := programVariables)
  proof_of_append_product_entail_wit_2 : append_product_entail_wit_2 (programVariables := programVariables)
  proof_of_append_product_return_wit_1 : append_product_return_wit_1 (programVariables := programVariables)
  proof_of_greater_big_entail_wit_1 : greater_big_entail_wit_1 (programVariables := programVariables)
  proof_of_greater_big_entail_wit_2 : greater_big_entail_wit_2 (programVariables := programVariables)
  proof_of_greater_big_return_wit_1 : greater_big_return_wit_1 (programVariables := programVariables)
  proof_of_greater_big_return_wit_2 : greater_big_return_wit_2 (programVariables := programVariables)
  proof_of_greater_big_return_wit_3 : greater_big_return_wit_3 (programVariables := programVariables)
  proof_of_P1018_entail_wit_1 : P1018_entail_wit_1 (programVariables := programVariables)
  proof_of_P1018_entail_wit_2 : P1018_entail_wit_2 (programVariables := programVariables)
  proof_of_P1018_entail_wit_3 : P1018_entail_wit_3 (programVariables := programVariables)
  proof_of_P1018_entail_wit_4 : P1018_entail_wit_4 (programVariables := programVariables)
  proof_of_P1018_entail_wit_5 : P1018_entail_wit_5 (programVariables := programVariables)
  proof_of_P1018_entail_wit_6 : P1018_entail_wit_6 (programVariables := programVariables)
  proof_of_P1018_entail_wit_7 : P1018_entail_wit_7 (programVariables := programVariables)
  proof_of_P1018_entail_wit_8 : P1018_entail_wit_8 (programVariables := programVariables)
  proof_of_P1018_entail_wit_11_1 : P1018_entail_wit_11_1 (programVariables := programVariables)
  proof_of_P1018_entail_wit_11_2 : P1018_entail_wit_11_2 (programVariables := programVariables)
  proof_of_P1018_entail_wit_12 : P1018_entail_wit_12 (programVariables := programVariables)
  proof_of_P1018_entail_wit_13 : P1018_entail_wit_13 (programVariables := programVariables)
  proof_of_P1018_entail_wit_14 : P1018_entail_wit_14 (programVariables := programVariables)
  proof_of_P1018_return_wit_1 : P1018_return_wit_1 (programVariables := programVariables)
  proof_of_P1018_partial_solve_wit_5_pure : P1018_partial_solve_wit_5_pure (programVariables := programVariables)
  proof_of_P1018_partial_solve_wit_6_pure : P1018_partial_solve_wit_6_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_goal
