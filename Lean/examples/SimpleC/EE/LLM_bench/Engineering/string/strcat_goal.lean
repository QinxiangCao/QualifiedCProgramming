import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program
import SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program_spec
import SimpleC.EE.LLM_bench.Engineering.string.string_h_program
import SimpleC.EE.LLM_bench.Engineering.string.stddef_h_program
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.string.strcat_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program
open SimpleC.EE.LLM_bench.Engineering.string.string_h_program
open SimpleC.EE.LLM_bench.Engineering.string.stddef_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance strcat_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def strcat_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strcat_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strcat_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
) ∨
(
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
)

noncomputable def strcat_safety_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((i + 1) <= INT_MAX) ”

noncomputable def strcat_safety_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def strcat_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strcat_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strcat_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) (j : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strcat_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) (j : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((i + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + j)) ”

noncomputable def strcat_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) (j : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”
) ∨
(
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) (j : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”
)

noncomputable def strcat_safety_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) (j : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
|--
  “ ((j + 1) <= INT_MAX) ”

noncomputable def strcat_safety_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) (j : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
|--
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def strcat_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) (j : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strcat_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) (j : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
|--
  “ ((i + (j + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + (j + 1))) ”

noncomputable def strcat_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) (j : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strcat_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (dst_str : (List Int)) (src_str : (List Int)) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ”
  &&  emp
)

noncomputable def strcat_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))

noncomputable def strcat_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) ,
  ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))

noncomputable def strcat_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (dst_str : (List Int)) (src_str : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ”
  &&  emp
)

noncomputable def strcat_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))

noncomputable def strcat_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))

noncomputable def strcat_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX) ” &&
  “ (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (dst_str ++ ((@sublist Int) ((0 : Int)) ((0 : Int)) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  (charArray.missing_i dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (0 : Int) (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (dst_str)))
|--
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ” &&
  “ (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ ((0 : Int) = (Znth (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int))) ”
  &&  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (dst_str ++ ((@sublist Int) ((0 : Int)) ((0 : Int)) (src_str))))
)

noncomputable def strcat_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  (charArray.missing_i dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (0 : Int) (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (dst_str)))
|--
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”

noncomputable def strcat_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  (charArray.missing_i dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (0 : Int) (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (dst_str)))
|--
  “ (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ”

noncomputable def strcat_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  (charArray.missing_i dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (0 : Int) (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (dst_str)))
|--
  “ ((0 : Int) = (Znth (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int))) ”

noncomputable def strcat_entail_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  (charArray.missing_i dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (0 : Int) (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (dst_str)))
|--
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (dst_str ++ ((@sublist Int) ((0 : Int)) ((0 : Int)) (src_str))))

noncomputable def strcat_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX) ” &&
  “ (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (dst_str : (List Int)) (src_str : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  TT && emp 
|--
  “ (j < ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  emp
)

noncomputable def strcat_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (j < ( SimpleC.stdlib.string_lib.string_length  (src_str)))

noncomputable def strcat_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) (j : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) + 1) (((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))) ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX) ” &&
  “ (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (j + 1)) (dst_str ++ ((@sublist Int) ((0 : Int)) ((j + 1)) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (j + 1)) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (j + 1)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (i : Int) (j : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) + 1) (((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))) ++ ((0 : Int) :: (@List.nil Int))))
|--
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (j + 1)) (dst_str ++ ((@sublist Int) ((0 : Int)) ((j + 1)) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (j + 1)) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
)

noncomputable def strcat_entail_wit_5_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (i : Int) (j : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) + 1) (((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))) ++ ((0 : Int) :: (@List.nil Int))))
|--
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (j + 1)) (dst_str ++ ((@sublist Int) ((0 : Int)) ((j + 1)) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (j + 1)) * sizeof(CHAR)))) # Char |-> ((0 : Int)))

noncomputable def strcat_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ (dest = dest) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  dest (dst_str ++ src_str))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
|--
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  ((dst_str ++ src_str))) + 1) ( SimpleC.stdlib.string_lib.c_string  ((dst_str ++ src_str))))
)

noncomputable def strcat_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH5 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
|--
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  ((dst_str ++ src_str))) + 1) ( SimpleC.stdlib.string_lib.c_string  ((dst_str ++ src_str))))

noncomputable def strcat_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) (j : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX) ” &&
  “ (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (((dest + ((i + j) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))

noncomputable def strcat_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (i : Int) (j : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX)) (PreH4 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j < ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1) < INT_MAX) ” &&
  “ (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (((dest + ((i + (j + 1)) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_missing_i dest (i + (j + 1)) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + ( SimpleC.stdlib.string_lib.string_length  (src_str))) + 1))
  ** (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))

noncomputable def strncat_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strncat_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strncat_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def strncat_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strncat_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strncat_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= n)) (PreH10 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strncat_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH8 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((i + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + j)) ”

noncomputable def strncat_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH8 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def strncat_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH8 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strncat_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH8 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
|--
  “ ((i + (j + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + (j + 1))) ”

noncomputable def strncat_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH8 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "dest" ) )) # Ptr |-> (dest))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strncat_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (dst_str : (List Int)) (src_str : (List Int)) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ”
  &&  emp
)

noncomputable def strncat_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))

noncomputable def strncat_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) ,
  ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))

noncomputable def strncat_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (dst_str : (List Int)) (src_str : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int))) ” &&
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ”
  &&  emp
)

noncomputable def strncat_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))

noncomputable def strncat_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))

noncomputable def strncat_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  ( SimpleC.stdlib.string_lib.store_string  dest dst_str)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX) ” &&
  “ (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (dst_str ++ ((@sublist Int) ((0 : Int)) ((0 : Int)) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  (charArray.missing_i dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (0 : Int) (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (dst_str)))
|--
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ” &&
  “ (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ ((0 : Int) = (Znth (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int))) ”
  &&  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (dst_str ++ ((@sublist Int) ((0 : Int)) ((0 : Int)) (src_str))))
)

noncomputable def strncat_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  (charArray.missing_i dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (0 : Int) (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (dst_str)))
|--
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”

noncomputable def strncat_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  (charArray.missing_i dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (0 : Int) (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (dst_str)))
|--
  “ (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ”

noncomputable def strncat_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  (charArray.missing_i dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (0 : Int) (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (dst_str)))
|--
  “ ((0 : Int) = (Znth (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int))) ”

noncomputable def strncat_entail_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (dst_str)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (dst_str) ((0 : Int))) ≠ (0 : Int)))) ,
  (charArray.missing_i dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (0 : Int) (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (dst_str)))
|--
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (0 : Int)) (dst_str ++ ((@sublist Int) ((0 : Int)) ((0 : Int)) (src_str))))

noncomputable def strncat_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH8 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) + 1) (((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))) ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg dest (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX) ” &&
  “ (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((j + 1) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (j + 1)) (dst_str ++ ((@sublist Int) ((0 : Int)) ((j + 1)) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (j + 1)) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (j + 1)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH8 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) + 1) (((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))) ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((j + 1) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (j + 1)) (dst_str ++ ((@sublist Int) ((0 : Int)) ((j + 1)) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (j + 1)) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
)

noncomputable def strncat_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH8 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) + 1) (((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))) ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((j + 1) <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”

noncomputable def strncat_entail_wit_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH8 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) + 1) (((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))) ++ ((0 : Int) :: (@List.nil Int))))
|--
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (j + 1)) (dst_str ++ ((@sublist Int) ((0 : Int)) ((j + 1)) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + (j + 1)) * sizeof(CHAR)))) # Char |-> ((0 : Int)))

noncomputable def strncat_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= n)) (PreH10 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  EX out : (List Int),
  “ ( SimpleC.stdlib.string_lib.strncat_result  dst_str src_str n out) ” &&
  “ (dest = dest) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  dest out)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (out)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH7 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= n)) (PreH10 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
|--
  EX out : (List Int),
  “ ( SimpleC.stdlib.string_lib.strncat_result  dst_str src_str n out) ”
  &&  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (out)) + 1) ( SimpleC.stdlib.string_lib.c_string  (out)))
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (out)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
)

noncomputable def strncat_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int))) (PreH2 : (j < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH8 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  EX out : (List Int),
  “ ( SimpleC.stdlib.string_lib.strncat_result  dst_str src_str n out) ” &&
  “ (dest = dest) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  dest out)
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (out)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
) ∨
(
forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) = (0 : Int))) (PreH2 : (j < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH8 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
|--
  EX out : (List Int),
  “ ( SimpleC.stdlib.string_lib.strncat_result  dst_str src_str n out) ”
  &&  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (out)) + 1) ( SimpleC.stdlib.string_lib.c_string  (out)))
  ** (charArray.undef_seg dest (( SimpleC.stdlib.string_lib.string_length  (out)) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
)

noncomputable def strncat_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH8 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (((dest + ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) * sizeof(CHAR)))) # Char |-> ((0 : Int)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** ( SimpleC.stdlib.string_lib.store_string  src src_str)
|--
  “ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int)) ” &&
  “ (j < n) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX) ” &&
  “ (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (((dest + ((i + j) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** (charArray.full dest (( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) (dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))

noncomputable def strncat_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcat_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dst_str : (List Int)) (src_str : (List Int)) (dest : Int) (src : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int))) (PreH2 : (j < n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  dst_str)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  src_str)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX)) (PreH8 : (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str)))) ,
  (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))
  ** (charArray.undef_seg dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
|--
  “ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) ≠ (0 : Int)) ” &&
  “ (j < n) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  dst_str) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  src_str) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1) < INT_MAX) ” &&
  “ (i = ( SimpleC.stdlib.string_lib.string_length  (dst_str))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ (j <= ( SimpleC.stdlib.string_lib.string_length  (src_str))) ”
  &&  (((dest + ((i + (j + 1)) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_missing_i dest (i + (j + 1)) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + n) + 1))
  ** (charArray.full dest ((( SimpleC.stdlib.string_lib.string_length  (dst_str)) + j) + 1) ((dst_str ++ ((@sublist Int) ((0 : Int)) (j) (src_str))) ++ ((Znth j ( SimpleC.stdlib.string_lib.c_string  (src_str)) (0 : Int)) :: (@List.nil Int))))
  ** (charArray.full src (( SimpleC.stdlib.string_lib.string_length  (src_str)) + 1) ( SimpleC.stdlib.string_lib.c_string  (src_str)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_strcat_safety_wit_1 : strcat_safety_wit_1 (programVariables := programVariables)
  proof_of_strcat_safety_wit_2 : strcat_safety_wit_2 (programVariables := programVariables)
  proof_of_strcat_safety_wit_4 : strcat_safety_wit_4 (programVariables := programVariables)
  proof_of_strcat_safety_wit_5 : strcat_safety_wit_5 (programVariables := programVariables)
  proof_of_strcat_safety_wit_6 : strcat_safety_wit_6 (programVariables := programVariables)
  proof_of_strcat_safety_wit_7 : strcat_safety_wit_7 (programVariables := programVariables)
  proof_of_strcat_safety_wit_9 : strcat_safety_wit_9 (programVariables := programVariables)
  proof_of_strcat_safety_wit_10 : strcat_safety_wit_10 (programVariables := programVariables)
  proof_of_strcat_safety_wit_11 : strcat_safety_wit_11 (programVariables := programVariables)
  proof_of_strcat_partial_solve_wit_1 : strcat_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_strcat_partial_solve_wit_2 : strcat_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_strncat_safety_wit_1 : strncat_safety_wit_1 (programVariables := programVariables)
  proof_of_strncat_safety_wit_2 : strncat_safety_wit_2 (programVariables := programVariables)
  proof_of_strncat_safety_wit_3 : strncat_safety_wit_3 (programVariables := programVariables)
  proof_of_strncat_safety_wit_4 : strncat_safety_wit_4 (programVariables := programVariables)
  proof_of_strncat_safety_wit_5 : strncat_safety_wit_5 (programVariables := programVariables)
  proof_of_strncat_safety_wit_6 : strncat_safety_wit_6 (programVariables := programVariables)
  proof_of_strncat_safety_wit_7 : strncat_safety_wit_7 (programVariables := programVariables)
  proof_of_strncat_safety_wit_8 : strncat_safety_wit_8 (programVariables := programVariables)
  proof_of_strncat_safety_wit_9 : strncat_safety_wit_9 (programVariables := programVariables)
  proof_of_strncat_safety_wit_10 : strncat_safety_wit_10 (programVariables := programVariables)
  proof_of_strncat_safety_wit_11 : strncat_safety_wit_11 (programVariables := programVariables)
  proof_of_strncat_partial_solve_wit_1 : strncat_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_strncat_partial_solve_wit_2 : strncat_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_strcat_safety_wit_3 : strcat_safety_wit_3 (programVariables := programVariables)
  proof_of_strcat_safety_wit_8 : strcat_safety_wit_8 (programVariables := programVariables)
  proof_of_strcat_entail_wit_1 : strcat_entail_wit_1 (programVariables := programVariables)
  proof_of_strcat_entail_wit_2 : strcat_entail_wit_2 (programVariables := programVariables)
  proof_of_strcat_entail_wit_3 : strcat_entail_wit_3 (programVariables := programVariables)
  proof_of_strcat_entail_wit_4 : strcat_entail_wit_4 (programVariables := programVariables)
  proof_of_strcat_entail_wit_5 : strcat_entail_wit_5 (programVariables := programVariables)
  proof_of_strcat_return_wit_1 : strcat_return_wit_1 (programVariables := programVariables)
  proof_of_strncat_entail_wit_1 : strncat_entail_wit_1 (programVariables := programVariables)
  proof_of_strncat_entail_wit_2 : strncat_entail_wit_2 (programVariables := programVariables)
  proof_of_strncat_entail_wit_3 : strncat_entail_wit_3 (programVariables := programVariables)
  proof_of_strncat_entail_wit_4 : strncat_entail_wit_4 (programVariables := programVariables)
  proof_of_strncat_return_wit_1 : strncat_return_wit_1 (programVariables := programVariables)
  proof_of_strncat_return_wit_2 : strncat_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Engineering.string.strcat_goal
