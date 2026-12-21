import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program
import SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program_spec
import SimpleC.EE.LLM_bench.Engineering.string.string_h_program
import SimpleC.EE.LLM_bench.Engineering.string.stddef_h_program
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program
open SimpleC.EE.LLM_bench.Engineering.string.string_h_program
open SimpleC.EE.LLM_bench.Engineering.string.stddef_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance strcpy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def strcpy_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH2 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** (charArray.undef_full dest (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strcpy_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH2 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (src_str)))
  ** (charArray.undef_seg dest i (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strcpy_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (i + 1) (((@sublist Int) ((0 : Int)) (i) (src_str)) ++ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def strcpy_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (i + 1) (((@sublist Int) ((0 : Int)) (i) (src_str)) ++ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strcpy_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (src_str)))
  ** (charArray.undef_seg dest i (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strcpy_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_str : (List Int)) (dest : Int) (src : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH2 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) ,
  (charArray.undef_full dest (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (charArray.full dest (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (src_str)))
  ** (charArray.undef_seg dest (0 : Int) (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (src_str : (List Int)) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH2 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ” &&
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (src_str)) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def strcpy_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH2 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) ,
  ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))

noncomputable def strcpy_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH2 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) ,
  (((@sublist Int) ((0 : Int)) ((0 : Int)) (src_str)) = (@List.nil Int))

noncomputable def strcpy_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (i + 1) (((@sublist Int) ((0 : Int)) (i) (src_str)) ++ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (charArray.full dest (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (src_str)))
  ** (charArray.undef_seg dest (i + 1) (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (src_str : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  TT && emp 
|--
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ” &&
  “ ((((@sublist Int) ((0 : Int)) (i) (src_str)) ++ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (src_str))) ”
  &&  emp
)

noncomputable def strcpy_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))

noncomputable def strcpy_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  ((((@sublist Int) ((0 : Int)) (i) (src_str)) ++ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (src_str)))

noncomputable def strcpy_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (i + 1) (((@sublist Int) ((0 : Int)) (i) (src_str)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
|--
  “ (dest = dest) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  dest src_str)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (src_str : (List Int)) (dest : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (i + 1) (((@sublist Int) ((0 : Int)) (i) (src_str)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
|--
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
)

noncomputable def strcpy_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (i + 1) (((@sublist Int) ((0 : Int)) (i) (src_str)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
|--
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))

noncomputable def strcpy_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (src_str)))
  ** (charArray.undef_seg dest i (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (((dest + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg dest (i + 1) (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (src_str)))

noncomputable def strcpy_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (src_str)))
  ** (charArray.undef_seg dest i (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int)) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (src_str)) < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (((dest + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg dest (i + 1) (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (src_str)))

noncomputable def strncpy_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_full dest n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strncpy_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (src_str)))
  ** (charArray.undef_seg dest i n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strncpy_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (i + 1) (((@sublist Int) ((0 : Int)) (i) (src_str)) ++ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) n)
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def strncpy_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (i + 1) (((@sublist Int) ((0 : Int)) (i) (src_str)) ++ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) n)
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strncpy_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (out : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ( SimpleC.stdlib.string_lib.strncpy_content  src_str i out)) (PreH8 : ((i < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= i))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full dest i out)
  ** (charArray.undef_seg dest i n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strncpy_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (out : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ( SimpleC.stdlib.string_lib.strncpy_content  src_str i out)) (PreH8 : ((i < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= i))) ,
  (charArray.full dest (i + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) n)
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def strncpy_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (out : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ( SimpleC.stdlib.string_lib.strncpy_content  src_str i out)) (PreH8 : ((i < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= i))) ,
  (charArray.full dest (i + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) n)
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strncpy_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) ,
  (charArray.undef_full dest n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (charArray.full dest (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (src_str)))
  ** (charArray.undef_seg dest (0 : Int) n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (src_str : (List Int)) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ” &&
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (src_str)) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def strncpy_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) ,
  ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))

noncomputable def strncpy_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < INT_MAX)) ,
  (((@sublist Int) ((0 : Int)) ((0 : Int)) (src_str)) = (@List.nil Int))

noncomputable def strncpy_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (i + 1) (((@sublist Int) ((0 : Int)) (i) (src_str)) ++ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) n)
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (charArray.full dest (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (src_str)))
  ** (charArray.undef_seg dest (i + 1) n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (src_str : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  TT && emp 
|--
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ” &&
  “ ((((@sublist Int) ((0 : Int)) (i) (src_str)) ++ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (src_str))) ”
  &&  emp
)

noncomputable def strncpy_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))

noncomputable def strncpy_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  ((((@sublist Int) ((0 : Int)) (i) (src_str)) ++ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (src_str)))

noncomputable def strncpy_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (src_str)))
  ** (charArray.undef_seg dest i n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  EX out : (List Int),
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ( SimpleC.stdlib.string_lib.strncpy_content  src_str i out) ” &&
  “ ((i < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= i)) ”
  &&  (charArray.full dest i out)
  ** (charArray.undef_seg dest i n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (src_str : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.string_lib.strncpy_content  src_str i ((@sublist Int) ((0 : Int)) (i) (src_str))) ”
  &&  emp
)

noncomputable def strncpy_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  ( SimpleC.stdlib.string_lib.strncpy_content  src_str i ((@sublist Int) ((0 : Int)) (i) (src_str)))

noncomputable def strncpy_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (src_str)))
  ** (charArray.undef_seg dest i n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  EX out : (List Int),
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ( SimpleC.stdlib.string_lib.strncpy_content  src_str i out) ” &&
  “ ((i < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= i)) ”
  &&  (charArray.full dest i out)
  ** (charArray.undef_seg dest i n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (src_str : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  TT && emp 
|--
  “ ((i < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= i)) ” &&
  “ ( SimpleC.stdlib.string_lib.strncpy_content  src_str i ((@sublist Int) ((0 : Int)) (i) (src_str))) ”
  &&  emp
)

noncomputable def strncpy_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  ((i < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= i))

noncomputable def strncpy_entail_wit_3_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  ( SimpleC.stdlib.string_lib.strncpy_content  src_str i ((@sublist Int) ((0 : Int)) (i) (src_str)))

noncomputable def strncpy_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (out : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ( SimpleC.stdlib.string_lib.strncpy_content  src_str i out)) (PreH8 : ((i < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= i))) ,
  (charArray.full dest (i + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (i + 1) n)
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
|--
  EX out_2 : (List Int),
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ( SimpleC.stdlib.string_lib.strncpy_content  src_str (i + 1) out_2) ” &&
  “ (((i + 1) < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= (i + 1))) ”
  &&  (charArray.full dest (i + 1) out_2)
  ** (charArray.undef_seg dest (i + 1) n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (src_str : (List Int)) (n : Int) (out : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ( SimpleC.stdlib.string_lib.strncpy_content  src_str i out)) (PreH8 : ((i < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= i))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.string_lib.strncpy_content  src_str (i + 1) (out ++ ((0 : Int) :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def strncpy_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (n : Int) (out : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ( SimpleC.stdlib.string_lib.strncpy_content  src_str i out)) (PreH8 : ((i < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= i))) ,
  ( SimpleC.stdlib.string_lib.strncpy_content  src_str (i + 1) (out ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def strncpy_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (out : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ( SimpleC.stdlib.string_lib.strncpy_content  src_str i out)) (PreH8 : ((i < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= i))) ,
  (charArray.full dest i out)
  ** (charArray.undef_seg dest i n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  EX out_2 : (List Int),
  “ ( SimpleC.stdlib.string_lib.strncpy_content  src_str n out_2) ” &&
  “ (dest = dest) ”
  &&  (charArray.full dest n out_2)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (src_str : (List Int)) (dest : Int) (n : Int) (out : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ( SimpleC.stdlib.string_lib.strncpy_content  src_str i out)) (PreH8 : ((i < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= i))) ,
  (charArray.full dest i out)
|--
  EX out_2 : (List Int),
  “ ( SimpleC.stdlib.string_lib.strncpy_content  src_str n out_2) ”
  &&  (charArray.full dest n out_2)
)

noncomputable def strncpy_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (src_str)))
  ** (charArray.undef_seg dest i n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (i <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (((dest + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg dest (i + 1) n)
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** (charArray.full dest i ((@sublist Int) ((0 : Int)) (i) (src_str)))

noncomputable def strncpy_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcpy_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (out : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : ( SimpleC.stdlib.string_lib.strncpy_content  src_str i out)) (PreH8 : ((i < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= i))) ,
  (charArray.full dest i out)
  ** (charArray.undef_seg dest i n)
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ (i < n) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ( SimpleC.stdlib.string_lib.strncpy_content  src_str i out) ” &&
  “ ((i < n) -> (( SimpleC.stdlib.string_lib.string_length  (src_str)) <= i)) ”
  &&  (((dest + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg dest (i + 1) n)
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** (charArray.full dest i out)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_strcpy_safety_wit_1 : strcpy_safety_wit_1 (programVariables := programVariables)
  proof_of_strcpy_safety_wit_2 : strcpy_safety_wit_2 (programVariables := programVariables)
  proof_of_strcpy_safety_wit_3 : strcpy_safety_wit_3 (programVariables := programVariables)
  proof_of_strcpy_safety_wit_4 : strcpy_safety_wit_4 (programVariables := programVariables)
  proof_of_strcpy_safety_wit_5 : strcpy_safety_wit_5 (programVariables := programVariables)
  proof_of_strcpy_partial_solve_wit_1 : strcpy_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_strcpy_partial_solve_wit_2 : strcpy_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_strncpy_safety_wit_1 : strncpy_safety_wit_1 (programVariables := programVariables)
  proof_of_strncpy_safety_wit_2 : strncpy_safety_wit_2 (programVariables := programVariables)
  proof_of_strncpy_safety_wit_3 : strncpy_safety_wit_3 (programVariables := programVariables)
  proof_of_strncpy_safety_wit_4 : strncpy_safety_wit_4 (programVariables := programVariables)
  proof_of_strncpy_safety_wit_5 : strncpy_safety_wit_5 (programVariables := programVariables)
  proof_of_strncpy_safety_wit_6 : strncpy_safety_wit_6 (programVariables := programVariables)
  proof_of_strncpy_safety_wit_7 : strncpy_safety_wit_7 (programVariables := programVariables)
  proof_of_strncpy_partial_solve_wit_1 : strncpy_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_strncpy_partial_solve_wit_2 : strncpy_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_strcpy_entail_wit_1 : strcpy_entail_wit_1 (programVariables := programVariables)
  proof_of_strcpy_entail_wit_2 : strcpy_entail_wit_2 (programVariables := programVariables)
  proof_of_strcpy_return_wit_1 : strcpy_return_wit_1 (programVariables := programVariables)
  proof_of_strncpy_entail_wit_1 : strncpy_entail_wit_1 (programVariables := programVariables)
  proof_of_strncpy_entail_wit_2 : strncpy_entail_wit_2 (programVariables := programVariables)
  proof_of_strncpy_entail_wit_3_1 : strncpy_entail_wit_3_1 (programVariables := programVariables)
  proof_of_strncpy_entail_wit_3_2 : strncpy_entail_wit_3_2 (programVariables := programVariables)
  proof_of_strncpy_entail_wit_4 : strncpy_entail_wit_4 (programVariables := programVariables)
  proof_of_strncpy_return_wit_1 : strncpy_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal
