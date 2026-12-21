import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program
import SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program_spec
import SimpleC.EE.LLM_bench.Engineering.string.string_h_program
import SimpleC.EE.LLM_bench.Engineering.string.stddef_h_program
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program
open SimpleC.EE.LLM_bench.Engineering.string.string_h_program
open SimpleC.EE.LLM_bench.Engineering.string.stddef_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance strcmp_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def strcmp_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strcmp_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (i : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH7 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strcmp_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH9 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def strcmp_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH9 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strcmp_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH9 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
) ∨
(
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH9 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
)

noncomputable def strcmp_safety_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH9 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))) <= INT_MAX) ”

noncomputable def strcmp_safety_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH9 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”

noncomputable def strcmp_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
) ∨
(
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
)

noncomputable def strcmp_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))) <= INT_MAX) ”

noncomputable def strcmp_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”

noncomputable def strcmp_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  str1) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  str2) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str1))) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str2))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int))))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
) ∨
(
forall (str1 : (List Int)) (str2 : (List Int)) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int))))) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str2))) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str1))) ”
  &&  emp
)

noncomputable def strcmp_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))

noncomputable def strcmp_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) ,
  ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str2)))

noncomputable def strcmp_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH3 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) ,
  ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str1)))

noncomputable def strcmp_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH9 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  str1) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  str2) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str1))) ” &&
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str2))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int))))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
) ∨
(
forall (str1 : (List Int)) (str2 : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH9 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  TT && emp 
|--
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str2))) ” &&
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str1))) ”
  &&  emp
)

noncomputable def strcmp_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH9 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str2)))

noncomputable def strcmp_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH9 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str1)))

noncomputable def strcmp_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ( SimpleC.stdlib.string_lib.strcmp_result  str1 str2 ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
) ∨
(
forall (str1 : (List Int)) (str2 : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.string_lib.strcmp_result  str1 str2 ((0 : Int) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
  &&  emp
)

noncomputable def strcmp_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH4 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ( SimpleC.stdlib.string_lib.strcmp_result  str1 str2 ((0 : Int) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))))

noncomputable def strcmp_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH9 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ( SimpleC.stdlib.string_lib.strcmp_result  str1 str2 ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
) ∨
(
forall (str1 : (List Int)) (str2 : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH9 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.string_lib.strcmp_result  str1 str2 ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
  &&  emp
)

noncomputable def strcmp_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH9 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ( SimpleC.stdlib.string_lib.strcmp_result  str1 str2 ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))))

noncomputable def strncmp_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strncmp_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH11 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strncmp_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def strncmp_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strncmp_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i = n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ False ”

noncomputable def strncmp_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : (i >= n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ False ”

noncomputable def strncmp_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i = n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH3 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH10 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH14 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ False ”

noncomputable def strncmp_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strncmp_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH3 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH10 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH14 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
) ∨
(
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH3 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH10 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH14 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
)

noncomputable def strncmp_safety_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH3 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH10 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH14 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))) <= INT_MAX) ”

noncomputable def strncmp_safety_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH3 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH10 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH14 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”

noncomputable def strncmp_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
) ∨
(
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
)

noncomputable def strncmp_safety_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))) <= INT_MAX) ”

noncomputable def strncmp_safety_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s1" ) )) # Ptr |-> (s1))
  ** ((( &( "s2" ) )) # Ptr |-> (s2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”

noncomputable def strncmp_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  str1) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  str2) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str1))) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str2))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int))))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
) ∨
(
forall (str1 : (List Int)) (str2 : (List Int)) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int))))) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str2))) ” &&
  “ ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str1))) ”
  &&  emp
)

noncomputable def strncmp_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))

noncomputable def strncmp_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) ,
  ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str2)))

noncomputable def strncmp_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH2 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH6 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) ,
  ((0 : Int) <= ( SimpleC.stdlib.string_lib.string_length  (str1)))

noncomputable def strncmp_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  str1) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  str2) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str1))) ” &&
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str2))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int))))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
) ∨
(
forall (str1 : (List Int)) (str2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  TT && emp 
|--
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str2))) ” &&
  “ ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str1))) ”
  &&  emp
)

noncomputable def strncmp_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str2)))

noncomputable def strncmp_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ((i + 1) <= ( SimpleC.stdlib.string_lib.string_length  (str1)))

noncomputable def strncmp_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ( SimpleC.stdlib.string_lib.strncmp_result  str1 str2 n ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
) ∨
(
forall (str1 : (List Int)) (str2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.string_lib.strncmp_result  str1 str2 n ((0 : Int) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
  &&  emp
)

noncomputable def strncmp_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ( SimpleC.stdlib.string_lib.strncmp_result  str1 str2 n ((0 : Int) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))))

noncomputable def strncmp_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH3 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH10 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH14 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ( SimpleC.stdlib.string_lib.strncmp_result  str1 str2 n ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
) ∨
(
forall (str1 : (List Int)) (str2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH3 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH10 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH14 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.string_lib.strncmp_result  str1 str2 n ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) ”
  &&  emp
)

noncomputable def strncmp_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int)))) (PreH3 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH10 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH14 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ( SimpleC.stdlib.string_lib.strncmp_result  str1 str2 n ((Znth i ( SimpleC.stdlib.string_lib.c_string  (str1)) (0 : Int)) - (Znth i ( SimpleC.stdlib.string_lib.c_string  (str2)) (0 : Int))))

noncomputable def strncmp_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (str1 : (List Int)) (str2 : (List Int)) (s1 : Int) (s2 : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
|--
  “ ( SimpleC.stdlib.string_lib.strncmp_result  str1 str2 n (0 : Int)) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s1 str1)
  ** ( SimpleC.stdlib.string_lib.store_string  s2 str2)
) ∨
(
forall (str1 : (List Int)) (str2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.string_lib.strncmp_result  str1 str2 n (0 : Int)) ”
  &&  emp
)

noncomputable def strncmp_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Engineering.string.strcmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (str1 : (List Int)) (str2 : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : ( SimpleC.stdlib.string_lib.valid_string  str1)) (PreH4 : ( SimpleC.stdlib.string_lib.valid_string  str2)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (str1)) < INT_MAX)) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (str2)) < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str1)))) (PreH12 : (i <= ( SimpleC.stdlib.string_lib.string_length  (str2)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str1))) ((0 : Int))) = ((@Znth Int) (k) (( SimpleC.stdlib.string_lib.c_string  (str2))) ((0 : Int)))))) ,
  ( SimpleC.stdlib.string_lib.strncmp_result  str1 str2 n (0 : Int))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_strcmp_safety_wit_1 : strcmp_safety_wit_1 (programVariables := programVariables)
  proof_of_strcmp_safety_wit_2 : strcmp_safety_wit_2 (programVariables := programVariables)
  proof_of_strcmp_safety_wit_3 : strcmp_safety_wit_3 (programVariables := programVariables)
  proof_of_strcmp_safety_wit_4 : strcmp_safety_wit_4 (programVariables := programVariables)
  proof_of_strncmp_safety_wit_1 : strncmp_safety_wit_1 (programVariables := programVariables)
  proof_of_strncmp_safety_wit_2 : strncmp_safety_wit_2 (programVariables := programVariables)
  proof_of_strncmp_safety_wit_3 : strncmp_safety_wit_3 (programVariables := programVariables)
  proof_of_strncmp_safety_wit_4 : strncmp_safety_wit_4 (programVariables := programVariables)
  proof_of_strncmp_safety_wit_5 : strncmp_safety_wit_5 (programVariables := programVariables)
  proof_of_strncmp_safety_wit_6 : strncmp_safety_wit_6 (programVariables := programVariables)
  proof_of_strncmp_safety_wit_7 : strncmp_safety_wit_7 (programVariables := programVariables)
  proof_of_strncmp_safety_wit_8 : strncmp_safety_wit_8 (programVariables := programVariables)
  proof_of_strcmp_safety_wit_5 : strcmp_safety_wit_5 (programVariables := programVariables)
  proof_of_strcmp_safety_wit_6 : strcmp_safety_wit_6 (programVariables := programVariables)
  proof_of_strcmp_entail_wit_1 : strcmp_entail_wit_1 (programVariables := programVariables)
  proof_of_strcmp_entail_wit_2 : strcmp_entail_wit_2 (programVariables := programVariables)
  proof_of_strcmp_return_wit_1 : strcmp_return_wit_1 (programVariables := programVariables)
  proof_of_strcmp_return_wit_2 : strcmp_return_wit_2 (programVariables := programVariables)
  proof_of_strncmp_safety_wit_9 : strncmp_safety_wit_9 (programVariables := programVariables)
  proof_of_strncmp_safety_wit_10 : strncmp_safety_wit_10 (programVariables := programVariables)
  proof_of_strncmp_entail_wit_1 : strncmp_entail_wit_1 (programVariables := programVariables)
  proof_of_strncmp_entail_wit_2 : strncmp_entail_wit_2 (programVariables := programVariables)
  proof_of_strncmp_return_wit_1 : strncmp_return_wit_1 (programVariables := programVariables)
  proof_of_strncmp_return_wit_2 : strncmp_return_wit_2 (programVariables := programVariables)
  proof_of_strncmp_return_wit_3 : strncmp_return_wit_3 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal
