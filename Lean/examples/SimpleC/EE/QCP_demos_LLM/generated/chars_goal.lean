import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.generated.chars_c_program
import SimpleC.EE.QCP_demos_LLM.generated.chars_c_program_spec

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.chars_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.generated.chars_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.QCP_demos_LLM.generated.chars_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance chars_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def chars_initialize_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.chars_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (m : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Char |-> (m))
  ** (charArray.undef_full a n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def chars_initialize_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.chars_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (charArray.full a (i + 1) (((@repeat_Z Int) (m) (i)) ++ (m :: (@List.nil Int))))
  ** (charArray.undef_seg a (i + 1) n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Char |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def chars_initialize_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.chars_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (charArray.full a (i + 1) (((@repeat_Z Int) (m) (i)) ++ (m :: (@List.nil Int))))
  ** (charArray.undef_seg a (i + 1) n)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Char |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def chars_initialize_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.chars_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (n : Int) (m : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  (charArray.undef_full a n)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.full a (0 : Int) ((@repeat_Z Int) (m) ((0 : Int))))
  ** (charArray.undef_seg a (0 : Int) n)
) ∨
(
forall (n : Int) (m : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) (m) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def chars_initialize_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.chars_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < INT_MAX)) ,
  (((@repeat_Z Int) (m) ((0 : Int))) = (@List.nil Int))

noncomputable def chars_initialize_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.chars_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (charArray.full a (i + 1) (((@repeat_Z Int) (m) (i)) ++ (m :: (@List.nil Int))))
  ** (charArray.undef_seg a (i + 1) n)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (charArray.full a (i + 1) ((@repeat_Z Int) (m) ((i + 1))))
  ** (charArray.undef_seg a (i + 1) n)
) ∨
(
forall (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) (m) (i)) ++ (m :: (@List.nil Int))) = ((@repeat_Z Int) (m) ((i + 1)))) ”
  &&  emp
)

noncomputable def chars_initialize_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.chars_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  ((((@repeat_Z Int) (m) (i)) ++ (m :: (@List.nil Int))) = ((@repeat_Z Int) (m) ((i + 1))))

noncomputable def chars_initialize_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.chars_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (charArray.full a i ((@repeat_Z Int) (m) (i)))
  ** (charArray.undef_seg a i n)
|--
  (charArray.full a n ((@repeat_Z Int) (m) (n)))
) ∨
(
forall (a : Int) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (charArray.full a i ((@repeat_Z Int) (m) (i)))
|--
  (charArray.full a n ((@repeat_Z Int) (m) (n)))
)

noncomputable def chars_initialize_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.chars_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (charArray.full a i ((@repeat_Z Int) (m) (i)))
|--
  (charArray.full a n ((@repeat_Z Int) (m) (n)))

noncomputable def chars_initialize_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.chars_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (n : Int) (m : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) ,
  (charArray.full a i ((@repeat_Z Int) (m) (i)))
  ** (charArray.undef_seg a i n)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ”
  &&  (((a + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg a (i + 1) n)
  ** (charArray.full a i ((@repeat_Z Int) (m) (i)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_chars_initialize_safety_wit_1 : chars_initialize_safety_wit_1 (programVariables := programVariables)
  proof_of_chars_initialize_safety_wit_2 : chars_initialize_safety_wit_2 (programVariables := programVariables)
  proof_of_chars_initialize_safety_wit_3 : chars_initialize_safety_wit_3 (programVariables := programVariables)
  proof_of_chars_initialize_partial_solve_wit_1 : chars_initialize_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_chars_initialize_entail_wit_1 : chars_initialize_entail_wit_1 (programVariables := programVariables)
  proof_of_chars_initialize_entail_wit_2 : chars_initialize_entail_wit_2 (programVariables := programVariables)
  proof_of_chars_initialize_return_wit_1 : chars_initialize_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.QCP_demos_LLM.generated.chars_goal
