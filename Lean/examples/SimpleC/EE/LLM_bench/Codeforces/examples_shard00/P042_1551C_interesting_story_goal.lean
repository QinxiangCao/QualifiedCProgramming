import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_lib
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P042_1551C_interesting_story_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Zlength (List Int)) (words_data)))) (PreH2 : (((@Zlength (List Int)) (words_data)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) -> ((0 : Int) < ((@Zlength Int) ((Znth i words_data __default)))))) (PreH4 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) ((Znth i words_data __default))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX)))) ,
  ((( &( "score" ) )) # Ptr |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charPtrArray2.full words n rows)
|--
  “ ((5 * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (5 * n)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Zlength (List Int)) (words_data)))) (PreH2 : (((@Zlength (List Int)) (words_data)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) -> ((0 : Int) < ((@Zlength Int) ((Znth i words_data __default)))))) (PreH4 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) ((Znth i words_data __default))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX)))) ,
  ((( &( "score" ) )) # Ptr |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charPtrArray2.full words n rows)
|--
  “ (5 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 5) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (retval : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength (List Int)) (words_data)))) (PreH3 : (((@Zlength (List Int)) (words_data)) <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) -> ((0 : Int) < ((@Zlength Int) ((Znth i words_data __default)))))) (PreH5 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) ((Znth i words_data __default))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (n = ((@Zlength (List Int)) (words_data)))) (PreH8 : (((@Zlength (List Int)) (rows)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full retval (5 * n))
  ** ((( &( "score" ) )) # Ptr |-> (retval))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charPtrArray2.full words n rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (row_ptr : Int) (i : Int) (score : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.full ( &( "cnt" ) ) 5 ((@repeat_Z Int) ((0 : Int)) (5)))
  ** ( SimpleC.stdlib.string_lib.store_string  row_ptr ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))
  ** ((( &( "len" ) )) # Int |-> (retval))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  “ (((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) ”
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ ((INT_MIN) <= ((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 ((@replace_Znth Int) (((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97)) (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) (cnt_data)))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 ((@replace_Znth Int) (((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97)) (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) (cnt_data)))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : (j >= len)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH16 : (((@Zlength Int) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem)) (PreH18 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH11 : ((0 : Int) <= c)) (PreH12 : (c <= 5)) (PreH13 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH14 : (((@Zlength Int) (cnt_data)) = 5)) (PreH15 : (ScoreRowState words_data i c score_mem)) (PreH16 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  “ (5 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 5) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  “ (((c * n) + i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((c * n) + i)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  “ ((c * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c * n)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ (((2 * (Znth c cnt_data (0 : Int))) - len) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * (Znth c cnt_data (0 : Int))) - len)) ”
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ (((2 * (Znth c cnt_data (0 : Int))) - len) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * (Znth c cnt_data (0 : Int))) - len)) ”
)

noncomputable def solver_safety_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ (((2 * (Znth c cnt_data (0 : Int))) - len) <= INT_MAX) ”

noncomputable def solver_safety_wit_15_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ ((INT_MIN) <= ((2 * (Znth c cnt_data (0 : Int))) - len)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ ((2 * (Znth c cnt_data (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * (Znth c cnt_data (0 : Int)))) ”
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ ((2 * (Znth c cnt_data (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * (Znth c cnt_data (0 : Int)))) ”
)

noncomputable def solver_safety_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ ((2 * (Znth c cnt_data (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_16_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ ((INT_MIN) <= (2 * (Znth c cnt_data (0 : Int)))) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (intArray.mixed_full score (5 * n) ((@replace_Znth (Option Int)) (((c * n) + i)) (((@Option.some Int) (((2 * (Znth c cnt_data (0 : Int))) - len)))) (score_mem)))
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (intArray.mixed_full score (5 * n) ((@replace_Znth (Option Int)) (((c * n) + i)) (((@Option.some Int) (((2 * (Znth c cnt_data (0 : Int))) - len)))) (score_mem)))
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH15 : (((@Zlength Int) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem)) (PreH17 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH15 : (((@Zlength Int) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem)) (PreH17 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : (((@Zlength Int) (scores)) = (5 * n))) (PreH7 : (ScoreTable words_data scores)) ,
  ((( &( "answer" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.full score (5 * n) scores)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : (((@Zlength Int) (scores)) = (5 * n))) (PreH7 : (ScoreTable words_data scores)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.full score (5 * n) scores)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 5)) (PreH8 : ((0 : Int) <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Int) (scores)) = (5 * n))) (PreH11 : (PreparedScoreTable words_data c scores)) (PreH12 : (AnswerState words_data c answer)) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.full score (5 * n) scores)
|--
  “ (5 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 5) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (before : (List Int)) (block : (List Int)) (after : (List Int)) (c : Int) (answer : Int) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c < 5)) (PreH8 : ((0 : Int) <= answer)) (PreH9 : (answer <= n)) (PreH10 : (PreparedScoreTable words_data c (before ++ (block ++ after)))) (PreH11 : (AnswerState words_data c answer)) (PreH12 : (((@Zlength Int) (before)) = (c * n))) (PreH13 : (((@Zlength Int) (block)) = n)) (PreH14 : (((@Zlength Int) (after)) = (((5 - c) - 1) * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (block)))) -> (((-200000) <= ((@Znth Int) (p) (block) ((0 : Int)))) ∧ (((@Znth Int) (p) (block) ((0 : Int))) <= 200000)))) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.seg score (0 : Int) (c * n) before)
  ** (intArray.full (score + ((c * n) * sizeof(INT))) n block)
  ** (intArray.seg score ((c + 1) * n) (5 * n) after)
|--
  “ ((c * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c * n)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c < 5)) (PreH8 : ((0 : Int) <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Int) (scores)) = (5 * n))) (PreH11 : (PreparedScoreTable words_data (c + 1) scores)) (PreH12 : (AnswerState words_data c answer)) (PreH13 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  ((( &( "take" ) )) # Int |->_)
  ** ((( &( "sum" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.full score (5 * n) scores)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c < 5)) (PreH8 : ((0 : Int) <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Int) (scores)) = (5 * n))) (PreH11 : (PreparedScoreTable words_data (c + 1) scores)) (PreH12 : (AnswerState words_data c answer)) (PreH13 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  ((( &( "sum" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.full score (5 * n) scores)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + (Znth ((c * n) + take) scores (0 : Int)))) ”
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + (Znth ((c * n) + take) scores (0 : Int)))) ”
)

noncomputable def solver_safety_wit_28_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_28_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((INT_MIN) <= (sum + (Znth ((c * n) + take) scores (0 : Int)))) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.full score (5 * n) scores)
|--
  “ (((c * n) + take) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((c * n) + take)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.full score (5 * n) scores)
|--
  “ ((c * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c * n)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + (Znth ((c * n) + take) scores (0 : Int)))) ”
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (sum + (Znth ((c * n) + take) scores (0 : Int)))) ”
)

noncomputable def solver_safety_wit_32_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= INT_MAX) ”

noncomputable def solver_safety_wit_32_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((INT_MIN) <= (sum + (Znth ((c * n) + take) scores (0 : Int)))) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ (((c * n) + take) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((c * n) + take)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> (sum))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((c * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c * n)) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> ((sum + (Znth ((c * n) + take) scores (0 : Int)))))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ ((take + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (take + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "take" ) )) # Int |-> (take))
  ** ((( &( "sum" ) )) # Int |-> ((sum + (Znth ((c * n) + take) scores (0 : Int)))))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take > answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (take))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.full score (5 * n) scores)
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take > answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (take))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.full score (5 * n) scores)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take <= answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.full score (5 * n) scores)
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take <= answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (charPtrArray2.full words n rows)
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.full score (5 * n) scores)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (retval : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength (List Int)) (words_data)))) (PreH3 : (((@Zlength (List Int)) (words_data)) <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) -> ((0 : Int) < ((@Zlength Int) ((Znth i words_data __default)))))) (PreH5 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) ((Znth i words_data __default))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (n = ((@Zlength (List Int)) (words_data)))) (PreH8 : (((@Zlength (List Int)) (rows)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX)))) ,
  (intArray.undef_full retval (5 * n))
  ** (charPtrArray2.full words n rows)
|--
  EX score_mem : (List (Option Int)),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength (Option Int)) (score_mem)) = (5 * n)) ” &&
  “ (ScoreBuildState words_data (0 : Int) score_mem) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.mixed_full retval (5 * n) score_mem)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (retval : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength (List Int)) (words_data)))) (PreH3 : (((@Zlength (List Int)) (words_data)) <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) -> ((0 : Int) < ((@Zlength Int) ((Znth i words_data __default)))))) (PreH5 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) ((Znth i words_data __default))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (n = ((@Zlength (List Int)) (words_data)))) (PreH8 : (((@Zlength (List Int)) (rows)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX)))) ,
  (intArray.undef_full retval (5 * n))
|--
  EX score_mem : (List (Option Int)),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength (Option Int)) (score_mem)) = (5 * n)) ” &&
  “ (ScoreBuildState words_data (0 : Int) score_mem) ”
  &&  (intArray.mixed_full retval (5 * n) score_mem)
)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (i : Int) (score : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  EX score_mem_2 : (List (Option Int)), EX row_ptr : Int,
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength (Option Int)) (score_mem_2)) = (5 * n)) ” &&
  “ (ScoreBuildState words_data i score_mem_2) ”
  &&  (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (intArray.mixed_full score (5 * n) score_mem_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (i : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  (charArray.full row_ptr ((@Zlength Int) ((Znth i rows __default))) (Znth i rows __default))
|--
  (charArray.full row_ptr (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
)

noncomputable def solver_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (i : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  (charArray.full row_ptr ((@Zlength Int) ((Znth i rows __default))) (Znth i rows __default))
|--
  (charArray.full row_ptr (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (row_ptr : Int) (i : Int) (score : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  (intArray.full ( &( "cnt" ) ) 5 ((@repeat_Z Int) ((0 : Int)) (5)))
  ** ( SimpleC.stdlib.string_lib.store_string  row_ptr ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  EX score_mem_2 : (List (Option Int)), EX cnt_data : (List Int), EX row_ptr_2 : Int,
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (retval = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < retval)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (((@Zlength (Option Int)) (score_mem_2)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data)) = 5) ” &&
  “ (ScoreBuildState words_data i score_mem_2) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) (0 : Int) cnt_data) ”
  &&  (charPtrArray2.missing_i words n i row_ptr_2 rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (charArray.full row_ptr_2 (retval + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (intArray.mixed_full score (5 * n) score_mem_2)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  TT && emp 
|--
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) (0 : Int) ((@repeat_Z Int) ((0 : Int)) (5))) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (5)))) = 5) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < ( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101))) ” &&
  “ (retval = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) (0 : Int) ((@repeat_Z Int) ((0 : Int)) (5)))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (5)))) = 5)

noncomputable def solver_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  ((0 : Int) <= retval)

noncomputable def solver_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q < ( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))

noncomputable def solver_entail_wit_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  (retval = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : (j < len)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH16 : (((@Zlength Int) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem)) (PreH18 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  “ ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97)) ” &&
  “ ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5) ” &&
  “ (len <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (len >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j < len) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= len) ” &&
  “ (((@Zlength (Option Int)) (score_mem)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data)) = 5) ” &&
  “ (ScoreBuildState words_data i score_mem) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (len >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j < len)) (PreH10 : (n = ((@Zlength (List Int)) (words_data)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 200000)) (PreH13 : ((TotalLength (words_data)) <= 200000)) (PreH14 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= len)) (PreH23 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH24 : (((@Zlength Int) (cnt_data)) = 5)) (PreH25 : (ScoreBuildState words_data i score_mem)) (PreH26 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  TT && emp 
|--
  “ ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5) ” &&
  “ ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (len >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j < len)) (PreH10 : (n = ((@Zlength (List Int)) (words_data)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 200000)) (PreH13 : ((TotalLength (words_data)) <= 200000)) (PreH14 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= len)) (PreH23 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH24 : (((@Zlength Int) (cnt_data)) = 5)) (PreH25 : (ScoreBuildState words_data i score_mem)) (PreH26 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (len >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j < len)) (PreH10 : (n = ((@Zlength (List Int)) (words_data)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 200000)) (PreH13 : ((TotalLength (words_data)) <= 200000)) (PreH14 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= len)) (PreH23 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH24 : (((@Zlength Int) (cnt_data)) = 5)) (PreH25 : (ScoreBuildState words_data i score_mem)) (PreH26 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 ((@replace_Znth Int) (((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97)) (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) (cnt_data)))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  EX score_mem_2 : (List (Option Int)), EX cnt_data_2 : (List Int), EX row_ptr_2 : Int,
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= len) ” &&
  “ (((@Zlength (Option Int)) (score_mem_2)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data_2)) = 5) ” &&
  “ (ScoreBuildState words_data i score_mem_2) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) (j + 1) cnt_data_2) ”
  &&  (charPtrArray2.missing_i words n i row_ptr_2 rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (charArray.full row_ptr_2 (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (intArray.mixed_full score (5 * n) score_mem_2)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  TT && emp 
|--
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) (j + 1) ((@replace_Znth Int) (((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97)) (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) (cnt_data))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97)) (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) (cnt_data)))) = 5) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) (j + 1) ((@replace_Znth Int) (((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97)) (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) (cnt_data)))

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97)) (((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int)) + 1)) (cnt_data)))) = 5)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : (j >= len)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH16 : (((@Zlength Int) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem)) (PreH18 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  EX score_mem_2 : (List (Option Int)), EX cnt_data_2 : (List Int), EX row_ptr_2 : Int,
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 5) ” &&
  “ (((@Zlength (Option Int)) (score_mem_2)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data_2)) = 5) ” &&
  “ (ScoreRowState words_data i (0 : Int) score_mem_2) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data_2) ”
  &&  (charPtrArray2.missing_i words n i row_ptr_2 rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (charArray.full row_ptr_2 (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (intArray.mixed_full score (5 * n) score_mem_2)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (j : Int) ,
forall (PreH1 : (j >= len)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH16 : (((@Zlength Int) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem)) (PreH18 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  TT && emp 
|--
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data) ” &&
  “ (ScoreRowState words_data i (0 : Int) score_mem) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (j : Int) ,
forall (PreH1 : (j >= len)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH16 : (((@Zlength Int) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem)) (PreH18 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)

noncomputable def solver_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (j : Int) ,
forall (PreH1 : (j >= len)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH16 : (((@Zlength Int) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem)) (PreH18 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (ScoreRowState words_data i (0 : Int) score_mem)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : (c < 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH15 : (((@Zlength Int) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem)) (PreH17 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  “ ((0 : Int) <= ((c * n) + i)) ” &&
  “ (((c * n) + i) < (5 * n)) ” &&
  “ (len <= INT_MAX) ” &&
  “ (len >= INT_MIN) ” &&
  “ (c < 5) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 5) ” &&
  “ (((@Zlength (Option Int)) (score_mem)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data)) = 5) ” &&
  “ (ScoreRowState words_data i c score_mem) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data) ”
  &&  ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (c : Int) ,
forall (PreH1 : (c <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (c >= INT_MIN)) (PreH6 : (len >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (c < 5)) (PreH10 : (n = ((@Zlength (List Int)) (words_data)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 200000)) (PreH13 : ((TotalLength (words_data)) <= 200000)) (PreH14 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH20 : ((0 : Int) <= c)) (PreH21 : (c <= 5)) (PreH22 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH23 : (((@Zlength Int) (cnt_data)) = 5)) (PreH24 : (ScoreRowState words_data i c score_mem)) (PreH25 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  TT && emp 
|--
  “ (((c * n) + i) < (5 * n)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (c : Int) ,
forall (PreH1 : (c <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (c >= INT_MIN)) (PreH6 : (len >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (c < 5)) (PreH10 : (n = ((@Zlength (List Int)) (words_data)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 200000)) (PreH13 : ((TotalLength (words_data)) <= 200000)) (PreH14 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH20 : ((0 : Int) <= c)) (PreH21 : (c <= 5)) (PreH22 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH23 : (((@Zlength Int) (cnt_data)) = 5)) (PreH24 : (ScoreRowState words_data i c score_mem)) (PreH25 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (((c * n) + i) < (5 * n))

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (intArray.mixed_full score (5 * n) ((@replace_Znth (Option Int)) (((c * n) + i)) (((@Option.some Int) (((2 * (Znth c cnt_data (0 : Int))) - len)))) (score_mem)))
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
|--
  EX score_mem_2 : (List (Option Int)), EX cnt_data_2 : (List Int), EX row_ptr_2 : Int,
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= 5) ” &&
  “ (((@Zlength (Option Int)) (score_mem_2)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data_2)) = 5) ” &&
  “ (ScoreRowState words_data i (c + 1) score_mem_2) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data_2) ”
  &&  (charPtrArray2.missing_i words n i row_ptr_2 rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (charArray.full row_ptr_2 (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (intArray.mixed_full score (5 * n) score_mem_2)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (c : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  TT && emp 
|--
  “ (ScoreRowState words_data i (c + 1) ((@replace_Znth (Option Int)) (((c * n) + i)) (((@Option.some Int) (((2 * (Znth c cnt_data (0 : Int))) - len)))) (score_mem))) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (((c * n) + i)) (((@Option.some Int) (((2 * (Znth c cnt_data (0 : Int))) - len)))) (score_mem)))) = (5 * n)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (c : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (ScoreRowState words_data i (c + 1) ((@replace_Znth (Option Int)) (((c * n) + i)) (((@Option.some Int) (((2 * (Znth c cnt_data (0 : Int))) - len)))) (score_mem)))

noncomputable def solver_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (i : Int) (len : Int) (c : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (((c * n) + i)) (((@Option.some Int) (((2 * (Znth c cnt_data (0 : Int))) - len)))) (score_mem)))) = (5 * n))

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH15 : (((@Zlength Int) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem)) (PreH17 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  EX score_mem_2 : (List (Option Int)),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength (Option Int)) (score_mem_2)) = (5 * n)) ” &&
  “ (ScoreBuildState words_data (i + 1) score_mem_2) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.mixed_full score (5 * n) score_mem_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) ,
forall (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH15 : (((@Zlength Int) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem)) (PreH17 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
|--
  “ (ScoreBuildState words_data (i + 1) score_mem) ”
  &&  (charPtrArray2.full words n rows)
)

noncomputable def solver_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) ,
forall (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH15 : (((@Zlength Int) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem)) (PreH17 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
|--
  “ (ScoreBuildState words_data (i + 1) score_mem) ”

noncomputable def solver_entail_wit_9_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) ,
forall (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH12 : ((0 : Int) <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH15 : (((@Zlength Int) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem)) (PreH17 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
|--
  (charPtrArray2.full words n rows)

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (i : Int) (score : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  EX scores : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ (((@Zlength Int) (scores)) = (5 * n)) ” &&
  “ (ScoreTable words_data scores) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (score_mem : (List (Option Int))) (i : Int) (score : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH12 : (ScoreBuildState words_data i score_mem)) ,
  (intArray.mixed_full score (5 * n) score_mem)
|--
  EX scores : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ (((@Zlength Int) (scores)) = (5 * n)) ” &&
  “ (ScoreTable words_data scores) ”
  &&  (intArray.full score (5 * n) scores)
)

noncomputable def solver_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : (((@Zlength Int) (scores)) = (5 * n))) (PreH7 : (ScoreTable words_data scores)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores)
|--
  EX scores_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 5) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (scores_2)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (0 : Int) scores_2) ” &&
  “ (AnswerState words_data (0 : Int) (0 : Int)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores_2) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores_2) ((0 : Int))) <= 200000))) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : (((@Zlength Int) (scores)) = (5 * n))) (PreH7 : (ScoreTable words_data scores)) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000))) ” &&
  “ (AnswerState words_data (0 : Int) (0 : Int)) ” &&
  “ (PreparedScoreTable words_data (0 : Int) scores) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : (((@Zlength Int) (scores)) = (5 * n))) (PreH7 : (ScoreTable words_data scores)) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))

noncomputable def solver_entail_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : (((@Zlength Int) (scores)) = (5 * n))) (PreH7 : (ScoreTable words_data scores)) ,
  (AnswerState words_data (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_11_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : (((@Zlength Int) (scores)) = (5 * n))) (PreH7 : (ScoreTable words_data scores)) ,
  (PreparedScoreTable words_data (0 : Int) scores)

noncomputable def solver_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (score : Int) ,
forall (PreH1 : (c < 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data c scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores)
|--
  EX before : (List Int), EX block : (List Int), EX after : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (PreparedScoreTable words_data c (before ++ (block ++ after))) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (((@Zlength Int) (before)) = (c * n)) ” &&
  “ (((@Zlength Int) (block)) = n) ” &&
  “ (((@Zlength Int) (after)) = (((5 - c) - 1) * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (block)))) -> (((-200000) <= ((@Znth Int) (p) (block) ((0 : Int)))) ∧ (((@Znth Int) (p) (block) ((0 : Int))) <= 200000))) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.seg score (0 : Int) (c * n) before)
  ** (intArray.full (score + ((c * n) * sizeof(INT))) n block)
  ** (intArray.seg score ((c + 1) * n) (5 * n) after)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (score : Int) ,
forall (PreH1 : (c < 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data c scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  (intArray.full score (5 * n) scores)
|--
  EX before : (List Int), EX block : (List Int), EX after : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (PreparedScoreTable words_data c (before ++ (block ++ after))) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (((@Zlength Int) (before)) = (c * n)) ” &&
  “ (((@Zlength Int) (block)) = n) ” &&
  “ (((@Zlength Int) (after)) = (((5 - c) - 1) * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (block)))) -> (((-200000) <= ((@Znth Int) (p) (block) ((0 : Int)))) ∧ (((@Znth Int) (p) (block) ((0 : Int))) <= 200000))) ”
  &&  (intArray.seg score (0 : Int) (c * n) before)
  ** (intArray.full (score + ((c * n) * sizeof(INT))) n block)
  ** (intArray.seg score ((c + 1) * n) (5 * n) after)
)

noncomputable def solver_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (before : (List Int)) (block : (List Int)) (after : (List Int)) (c : Int) (answer : Int) (score : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation block sorted)) (PreH2 : (decreasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (n = ((@Zlength (List Int)) (words_data)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((TotalLength (words_data)) <= 200000)) (PreH8 : (((@Zlength (List Int)) (rows)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c < 5)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= n)) (PreH13 : (PreparedScoreTable words_data c (before ++ (block ++ after)))) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (((@Zlength Int) (before)) = (c * n))) (PreH16 : (((@Zlength Int) (block)) = n)) (PreH17 : (((@Zlength Int) (after)) = (((5 - c) - 1) * n))) (PreH18 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (block)))) -> (((-200000) <= ((@Znth Int) (p) (block) ((0 : Int)))) ∧ (((@Znth Int) (p) (block) ((0 : Int))) <= 200000)))) ,
  (intArray.full (score + ((c * n) * sizeof(INT))) n sorted)
  ** (charPtrArray2.full words n rows)
  ** (intArray.seg score (0 : Int) (c * n) before)
  ** (intArray.seg score ((c + 1) * n) (5 * n) after)
|--
  EX scores : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (((@Zlength Int) (scores)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000))) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (before : (List Int)) (block : (List Int)) (after : (List Int)) (c : Int) (answer : Int) (score : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation block sorted)) (PreH2 : (decreasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (n = ((@Zlength (List Int)) (words_data)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((TotalLength (words_data)) <= 200000)) (PreH8 : (((@Zlength (List Int)) (rows)) = n)) (PreH9 : ((0 : Int) <= c)) (PreH10 : (c < 5)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= n)) (PreH13 : (PreparedScoreTable words_data c (before ++ (block ++ after)))) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (((@Zlength Int) (before)) = (c * n))) (PreH16 : (((@Zlength Int) (block)) = n)) (PreH17 : (((@Zlength Int) (after)) = (((5 - c) - 1) * n))) (PreH18 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (block)))) -> (((-200000) <= ((@Znth Int) (p) (block) ((0 : Int)))) ∧ (((@Znth Int) (p) (block) ((0 : Int))) <= 200000)))) ,
  (intArray.full (score + ((c * n) * sizeof(INT))) n sorted)
  ** (intArray.seg score (0 : Int) (c * n) before)
  ** (intArray.seg score ((c + 1) * n) (5 * n) after)
|--
  EX scores : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (((@Zlength Int) (scores)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000))) ”
  &&  (intArray.full score (5 * n) scores)
)

noncomputable def solver_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c < 5)) (PreH8 : ((0 : Int) <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Int) (scores)) = (5 * n))) (PreH11 : (PreparedScoreTable words_data (c + 1) scores)) (PreH12 : (AnswerState words_data c answer)) (PreH13 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores)
|--
  EX scores_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (((@Zlength Int) (scores_2)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores_2) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores_2))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores_2) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores_2) ((0 : Int))) <= 200000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= ((c * n) + (0 : Int))) ” &&
  “ (((0 : Int) < n) -> (((c * n) + (0 : Int)) < (5 * n))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 200000) ” &&
  “ (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores_2)) (0 : Int) (0 : Int)) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c < 5)) (PreH8 : ((0 : Int) <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Int) (scores)) = (5 * n))) (PreH11 : (PreparedScoreTable words_data (c + 1) scores)) (PreH12 : (AnswerState words_data c answer)) (PreH13 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  TT && emp 
|--
  “ (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) (0 : Int) (0 : Int)) ” &&
  “ (((0 : Int) < n) -> (((c * n) + (0 : Int)) < (5 * n))) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c < 5)) (PreH8 : ((0 : Int) <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Int) (scores)) = (5 * n))) (PreH11 : (PreparedScoreTable words_data (c + 1) scores)) (PreH12 : (AnswerState words_data c answer)) (PreH13 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c < 5)) (PreH8 : ((0 : Int) <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Int) (scores)) = (5 * n))) (PreH11 : (PreparedScoreTable words_data (c + 1) scores)) (PreH12 : (AnswerState words_data c answer)) (PreH13 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  (((0 : Int) < n) -> (((c * n) + (0 : Int)) < (5 * n)))

noncomputable def solver_entail_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** (charPtrArray2.full words n rows)
|--
  EX scores_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (((@Zlength Int) (scores_2)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores_2) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores_2))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores_2) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores_2) ((0 : Int))) <= 200000))) ” &&
  “ ((0 : Int) <= (take + 1)) ” &&
  “ ((take + 1) <= n) ” &&
  “ ((0 : Int) <= ((c * n) + (take + 1))) ” &&
  “ (((take + 1) < n) -> (((c * n) + (take + 1)) < (5 * n))) ” &&
  “ ((0 : Int) <= (sum + (Znth ((c * n) + take) scores (0 : Int)))) ” &&
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= 200000) ” &&
  “ (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores_2)) (take + 1) (sum + (Znth ((c * n) + take) scores (0 : Int)))) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  TT && emp 
|--
  “ (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) (take + 1) (sum + (Znth ((c * n) + take) scores (0 : Int)))) ” &&
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= 200000) ” &&
  “ (((take + 1) < n) -> (((c * n) + (take + 1)) < (5 * n))) ”
  &&  emp
)

noncomputable def solver_entail_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) (take + 1) (sum + (Znth ((c * n) + take) scores (0 : Int))))

noncomputable def solver_entail_wit_15_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= 200000)

noncomputable def solver_entail_wit_15_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (((take + 1) < n) -> (((c * n) + (take + 1)) < (5 * n)))

noncomputable def solver_entail_wit_16_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take >= n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores)
|--
  EX scores_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ ((0 : Int) <= take) ” &&
  “ (take <= n) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= 200000) ” &&
  “ (((@Zlength Int) (scores_2)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores_2) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores_2)) take sum) ” &&
  “ (LetterBest words_data (97 + c) take) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : (take >= n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  TT && emp 
|--
  “ (LetterBest words_data (97 + c) take) ”
  &&  emp
)

noncomputable def solver_entail_wit_16_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : (take >= n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (LetterBest words_data (97 + c) take)

noncomputable def solver_entail_wit_16_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** (charPtrArray2.full words n rows)
|--
  EX scores_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ ((0 : Int) <= take) ” &&
  “ (take <= n) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= 200000) ” &&
  “ (((@Zlength Int) (scores_2)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores_2) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores_2)) take sum) ” &&
  “ (LetterBest words_data (97 + c) take) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  TT && emp 
|--
  “ (LetterBest words_data (97 + c) take) ”
  &&  emp
)

noncomputable def solver_entail_wit_16_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) <= (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (LetterBest words_data (97 + c) take)

noncomputable def solver_entail_wit_17_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take > answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores)
|--
  EX scores_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= 5) ” &&
  “ ((0 : Int) <= take) ” &&
  “ (take <= n) ” &&
  “ (((@Zlength Int) (scores_2)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores_2) ” &&
  “ (AnswerState words_data (c + 1) take) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores_2) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores_2) ((0 : Int))) <= 200000))) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : (take > answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000))) ” &&
  “ (AnswerState words_data (c + 1) take) ”
  &&  emp
)

noncomputable def solver_entail_wit_17_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : (take > answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))

noncomputable def solver_entail_wit_17_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : (take > answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  (AnswerState words_data (c + 1) take)

noncomputable def solver_entail_wit_17_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take <= answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores)
|--
  EX scores_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (((@Zlength Int) (scores_2)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores_2) ” &&
  “ (AnswerState words_data (c + 1) answer) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores_2) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores_2) ((0 : Int))) <= 200000))) ”
  &&  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores_2)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : (take <= answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000))) ” &&
  “ (AnswerState words_data (c + 1) answer) ”
  &&  emp
)

noncomputable def solver_entail_wit_17_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : (take <= answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))

noncomputable def solver_entail_wit_17_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) ,
forall (PreH1 : (take <= answer)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : ((0 : Int) <= take)) (PreH12 : (take <= n)) (PreH13 : ((0 : Int) <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Int) (scores)) = (5 * n))) (PreH16 : (PreparedScoreTable words_data (c + 1) scores)) (PreH17 : (AnswerState words_data c answer)) (PreH18 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) (PreH19 : (LetterBest words_data (97 + c) take)) ,
  (AnswerState words_data (c + 1) answer)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) ,
forall (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data c scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  (charPtrArray2.full words n rows)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_lib.Spec  words_data answer) ”
  &&  (charPtrArray2.full words n rows)
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) ,
forall (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data c scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_lib.Spec  words_data answer) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) ,
forall (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data c scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_lib.Spec  words_data answer)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Zlength (List Int)) (words_data)))) (PreH2 : (((@Zlength (List Int)) (words_data)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) -> ((0 : Int) < ((@Zlength Int) ((Znth i words_data __default)))))) (PreH4 : forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) ((Znth i words_data __default))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX)))) ,
  (charPtrArray2.full words n rows)
|--
  “ ((0 : Int) <= (5 * n)) ” &&
  “ (((5 * n) * sizeof(INT)) = ((5 * n) * sizeof(INT))) ” &&
  “ (1 <= ((@Zlength (List Int)) (words_data))) ” &&
  “ (((@Zlength (List Int)) (words_data)) <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) -> ((0 : Int) < ((@Zlength Int) ((Znth i words_data __default))))) ” &&
  “ forall (i : Int), forall (j : Int), ((((((0 : Int) <= i) ∧ (i < ((@Zlength (List Int)) (words_data)))) ∧ ((0 : Int) <= j)) ∧ (j < ((@Zlength Int) ((Znth i words_data __default))))) -> ((97 <= ((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((@Znth (List Int)) (i) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX))) ”
  &&  (charPtrArray2.full words n rows)

noncomputable def solver_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (row_ptr : Int) (i : Int) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH11 : (ScoreBuildState words_data i score_mem)) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ”
) ∨
(
forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (row_ptr : Int) (i : Int) (score : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (n = ((@Zlength (List Int)) (words_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((TotalLength (words_data)) <= 200000)) (PreH9 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH10 : (((@Zlength (List Int)) (rows)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH15 : (ScoreBuildState words_data i score_mem)) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX) ”
)

noncomputable def solver_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (row_ptr : Int) (i : Int) (score : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (n = ((@Zlength (List Int)) (words_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((TotalLength (words_data)) <= 200000)) (PreH9 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH10 : (((@Zlength (List Int)) (rows)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH15 : (ScoreBuildState words_data i score_mem)) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ”

noncomputable def solver_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (row_ptr : Int) (i : Int) (score : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (n = ((@Zlength (List Int)) (words_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((TotalLength (words_data)) <= 200000)) (PreH9 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH10 : (((@Zlength (List Int)) (rows)) = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH15 : (ScoreBuildState words_data i score_mem)) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** ((( &( "score" ) )) # Ptr |-> (score))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX) ”

noncomputable def solver_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (row_ptr : Int) (i : Int) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH11 : (ScoreBuildState words_data i score_mem)) ,
  (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) < INT_MAX) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength (Option Int)) (score_mem)) = (5 * n)) ” &&
  “ (ScoreBuildState words_data i score_mem) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  row_ptr ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.mixed_full score (5 * n) score_mem)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_2_pure (programVariables := programVariables) -> solver_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  “ ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97)) ” &&
  “ ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5) ” &&
  “ (len <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (len >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j < len) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= len) ” &&
  “ (((@Zlength (Option Int)) (score_mem)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data)) = 5) ” &&
  “ (ScoreBuildState words_data i score_mem) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data) ”
  &&  (((row_ptr + (j * sizeof(CHAR)))) # Char |-> ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int))))
  ** (charArray.missing_i row_ptr j (0 : Int) (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  “ ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97)) ” &&
  “ ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5) ” &&
  “ (len <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (len >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j < len) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= len) ” &&
  “ (((@Zlength (Option Int)) (score_mem)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data)) = 5) ” &&
  “ (ScoreBuildState words_data i score_mem) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data) ”
  &&  (((( &( "cnt" ) ) + (((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) * sizeof(INT)))) # Int |-> ((Znth ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) cnt_data (0 : Int))))
  ** (intArray.missing_i ( &( "cnt" ) ) ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) (0 : Int) 5 cnt_data)
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.mixed_full score (5 * n) score_mem)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (j : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97))) (PreH2 : ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (List Int)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH13 : (((@Zlength (List Int)) (rows)) = n)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101)))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH22 : (((@Zlength Int) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem)) (PreH24 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ ((0 : Int) <= (((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97)) ” &&
  “ ((((@Znth Int) (j) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) - 97) < 5) ” &&
  “ (len <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (len >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j < len) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < len)) -> ((97 <= ((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int)))) ∧ (((@Znth Int) (q) (( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ((0 : Int))) <= 101))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= len) ” &&
  “ (((@Zlength (Option Int)) (score_mem)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data)) = 5) ” &&
  “ (ScoreBuildState words_data i score_mem) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) j cnt_data) ”
  &&  (((( &( "cnt" ) ) + (((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "cnt" ) ) ((Znth j ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))) (0 : Int)) - 97) (0 : Int) 5 cnt_data)
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.mixed_full score (5 * n) score_mem)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (intArray.mixed_full score (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
|--
  “ ((0 : Int) <= ((c * n) + i)) ” &&
  “ (((c * n) + i) < (5 * n)) ” &&
  “ (len <= INT_MAX) ” &&
  “ (len >= INT_MIN) ” &&
  “ (c < 5) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 5) ” &&
  “ (((@Zlength (Option Int)) (score_mem)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data)) = 5) ” &&
  “ (ScoreRowState words_data i c score_mem) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data) ”
  &&  (((( &( "cnt" ) ) + (c * sizeof(INT)))) # Int |-> ((Znth c cnt_data (0 : Int))))
  ** (intArray.missing_i ( &( "cnt" ) ) c (0 : Int) 5 cnt_data)
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (intArray.mixed_full score (5 * n) score_mem)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (score_mem : (List (Option Int))) (cnt_data : (List Int)) (row_ptr : Int) (i : Int) (len : Int) (c : Int) (score : Int) ,
forall (PreH1 : ((0 : Int) <= ((c * n) + i))) (PreH2 : (((c * n) + i) < (5 * n))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (List Int)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101)))) (PreH11 : (((@Zlength (List Int)) (rows)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))) (PreH16 : ((0 : Int) <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (Option Int)) (score_mem)) = (5 * n))) (PreH19 : (((@Zlength Int) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem)) (PreH21 : (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data)) ,
  (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))
  ** (intArray.mixed_full score (5 * n) score_mem)
|--
  “ ((0 : Int) <= ((c * n) + i)) ” &&
  “ (((c * n) + i) < (5 * n)) ” &&
  “ (len <= INT_MAX) ” &&
  “ (len >= INT_MIN) ” &&
  “ (c < 5) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))) ((0 : Int))) <= 101))) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int)))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (words_data) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (len = ((@Zlength Int) (((@Znth (List Int)) (i) (words_data) ((@List.nil Int)))))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 5) ” &&
  “ (((@Zlength (Option Int)) (score_mem)) = (5 * n)) ” &&
  “ (((@Zlength Int) (cnt_data)) = 5) ” &&
  “ (ScoreRowState words_data i c score_mem) ” &&
  “ (CountPrefixState ((@Znth (List Int)) (i) (words_data) ((@List.nil Int))) len cnt_data) ”
  &&  (((score + (((c * n) + i) * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i score ((c * n) + i) (0 : Int) (5 * n) score_mem)
  ** (intArray.full ( &( "cnt" ) ) 5 cnt_data)
  ** (charPtrArray2.missing_i words n i row_ptr rows)
  ** (((words + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (len + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (i) (words_data) ((@List.nil Int))))))

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (before : (List Int)) (block : (List Int)) (after : (List Int)) (c : Int) (answer : Int) (score : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c < 5)) (PreH8 : ((0 : Int) <= answer)) (PreH9 : (answer <= n)) (PreH10 : (PreparedScoreTable words_data c (before ++ (block ++ after)))) (PreH11 : (AnswerState words_data c answer)) (PreH12 : (((@Zlength Int) (before)) = (c * n))) (PreH13 : (((@Zlength Int) (block)) = n)) (PreH14 : (((@Zlength Int) (after)) = (((5 - c) - 1) * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (block)))) -> (((-200000) <= ((@Znth Int) (p) (block) ((0 : Int)))) ∧ (((@Znth Int) (p) (block) ((0 : Int))) <= 200000)))) ,
  (charPtrArray2.full words n rows)
  ** (intArray.seg score (0 : Int) (c * n) before)
  ** (intArray.full (score + ((c * n) * sizeof(INT))) n block)
  ** (intArray.seg score ((c + 1) * n) (5 * n) after)
|--
  “ (n = ((@Zlength Int) (block))) ” &&
  “ (sizeof(INT) = sizeof(INT)) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (PreparedScoreTable words_data c (before ++ (block ++ after))) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (((@Zlength Int) (before)) = (c * n)) ” &&
  “ (((@Zlength Int) (block)) = n) ” &&
  “ (((@Zlength Int) (after)) = (((5 - c) - 1) * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (block)))) -> (((-200000) <= ((@Znth Int) (p) (block) ((0 : Int)))) ∧ (((@Znth Int) (p) (block) ((0 : Int))) <= 200000))) ”
  &&  (intArray.full (score + ((c * n) * sizeof(INT))) n block)
  ** (charPtrArray2.full words n rows)
  ** (intArray.seg score (0 : Int) (c * n) before)
  ** (intArray.seg score ((c + 1) * n) (5 * n) after)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c < 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data (c + 1) scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH16 : ((0 : Int) <= take)) (PreH17 : (take <= n)) (PreH18 : ((0 : Int) <= ((c * n) + take))) (PreH19 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH20 : ((0 : Int) <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores)
|--
  “ (take < n) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (((@Zlength Int) (scores)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000))) ” &&
  “ ((0 : Int) <= take) ” &&
  “ (take <= n) ” &&
  “ ((0 : Int) <= ((c * n) + take)) ” &&
  “ ((take < n) -> (((c * n) + take) < (5 * n))) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= 200000) ” &&
  “ (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum) ”
  &&  (((score + (((c * n) + take) * sizeof(INT)))) # Int |-> ((Znth ((c * n) + take) scores (0 : Int))))
  ** (intArray.missing_i score ((c * n) + take) (0 : Int) (5 * n) scores)
  ** (charPtrArray2.full words n rows)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (take : Int) (sum : Int) (score : Int) ,
forall (PreH1 : ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int))) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (List Int)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c < 5)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Int) (scores)) = (5 * n))) (PreH13 : (PreparedScoreTable words_data (c + 1) scores)) (PreH14 : (AnswerState words_data c answer)) (PreH15 : (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) (PreH17 : ((0 : Int) <= take)) (PreH18 : (take <= n)) (PreH19 : ((0 : Int) <= ((c * n) + take))) (PreH20 : ((take < n) -> (((c * n) + take) < (5 * n)))) (PreH21 : ((0 : Int) <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum)) ,
  (intArray.full score (5 * n) scores)
  ** (charPtrArray2.full words n rows)
|--
  “ ((sum + (Znth ((c * n) + take) scores (0 : Int))) > (0 : Int)) ” &&
  “ (take < n) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (((@Zlength Int) (scores)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data (c + 1) scores) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ (decreasing ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000))) ” &&
  “ ((0 : Int) <= take) ” &&
  “ (take <= n) ” &&
  “ ((0 : Int) <= ((c * n) + take)) ” &&
  “ ((take < n) -> (((c * n) + take) < (5 * n))) ” &&
  “ ((0 : Int) <= sum) ” &&
  “ (sum <= 200000) ” &&
  “ (PositivePrefixState ((@sublist Int) ((c * n)) (((c + 1) * n)) (scores)) take sum) ”
  &&  (((score + (((c * n) + take) * sizeof(INT)))) # Int |-> ((Znth ((c * n) + take) scores (0 : Int))))
  ** (intArray.missing_i score ((c * n) + take) (0 : Int) (5 * n) scores)
  ** (charPtrArray2.full words n rows)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (words_data : (List (List Int))) (rows : (List (List Int))) (words : Int) (n : Int) (scores : (List Int)) (c : Int) (answer : Int) (score : Int) ,
forall (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (List Int)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 5)) (PreH9 : ((0 : Int) <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Int) (scores)) = (5 * n))) (PreH12 : (PreparedScoreTable words_data c scores)) (PreH13 : (AnswerState words_data c answer)) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000)))) ,
  (charPtrArray2.full words n rows)
  ** (intArray.full score (5 * n) scores)
|--
  “ (c >= 5) ” &&
  “ (n = ((@Zlength (List Int)) (words_data))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((TotalLength (words_data)) <= 200000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 5) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= n) ” &&
  “ (((@Zlength Int) (scores)) = (5 * n)) ” &&
  “ (PreparedScoreTable words_data c scores) ” &&
  “ (AnswerState words_data c answer) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (5 * n))) -> (((-200000) <= ((@Znth Int) (p) (scores) ((0 : Int)))) ∧ (((@Znth Int) (p) (scores) ((0 : Int))) <= 200000))) ”
  &&  (intArray.full score (5 * ((@Zlength (List Int)) (words_data))) scores)
  ** (charPtrArray2.full words n rows)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
  proof_of_solver_safety_wit_35 : solver_safety_wit_35 (programVariables := programVariables)
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
  proof_of_solver_safety_wit_37 : solver_safety_wit_37 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
  proof_of_solver_safety_wit_40 : solver_safety_wit_40 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_11 : solver_entail_wit_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_12 : solver_entail_wit_12 (programVariables := programVariables)
  proof_of_solver_entail_wit_13 : solver_entail_wit_13 (programVariables := programVariables)
  proof_of_solver_entail_wit_14 : solver_entail_wit_14 (programVariables := programVariables)
  proof_of_solver_entail_wit_15 : solver_entail_wit_15 (programVariables := programVariables)
  proof_of_solver_entail_wit_16_1 : solver_entail_wit_16_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_16_2 : solver_entail_wit_16_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_17_1 : solver_entail_wit_17_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_17_2 : solver_entail_wit_17_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_goal
