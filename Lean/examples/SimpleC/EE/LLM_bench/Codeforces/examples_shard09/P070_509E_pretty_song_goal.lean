import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P070_509E_pretty_song_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (old_pre0 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (old_pre0))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (old_pre0 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (old_pre0))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH9 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |->_)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (65 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 65) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |->_)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (69 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 69) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |->_)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (73 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 73) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |->_)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (79 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 79) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |->_)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (85 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 85) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |->_)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (89 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 89) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |-> ((0 : Int)))
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |-> (1))
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |-> (1))
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |-> (1))
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |-> (1))
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |-> (1))
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |-> (1))
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |-> (1))
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |-> (1))
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |-> (1))
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |-> (1))
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |-> (1))
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |-> (1))
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "v" ) )) # Int |-> ((0 : Int)))
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_24_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_24_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_26_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_26_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_27_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_27_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_28_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_28_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_29_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_29_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> (1))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> ((0 : Int)))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int))) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> ((0 : Int)))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int))) ”
)

noncomputable def solver_safety_wit_30_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> ((0 : Int)))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_30_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "v" ) )) # Int |-> ((0 : Int)))
  ** (charArray.full s n text)
  ** ((( &( "c" ) )) # Char |-> ((Znth i text (0 : Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int))) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int))) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int))) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_pp0 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH7 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) pre_values (0 : Int))))
  ** (int64Array.missing_i pre (0 : Int) (0 : Int) (n + 1) pre_values)
  ** (((pp + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (old_pp0))
  ** (int64Array.missing_i_shape pp (0 : Int) (0 : Int) (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_pp0 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH7 : (VowelPrefixCounts text pre_values)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) pre_values (0 : Int))))
  ** (int64Array.missing_i pre (0 : Int) (0 : Int) (n + 1) pre_values)
  ** (((pp + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (old_pp0))
  ** (int64Array.missing_i_shape pp (0 : Int) (0 : Int) (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH7 : (((@Zlength Int) (pp_values)) = 1)) (PreH8 : ((Znth (0 : Int) pp_values (0 : Int)) = (Znth (0 : Int) pre_values (0 : Int)))) (PreH9 : (VowelPrefixCounts text pre_values)) (PreH10 : (PrefixCountTotals pre_values pp_values)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg pp (0 : Int) 1 pp_values)
  ** (int64Array.seg_shape pp 1 (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (int64Array.full pp (i + 1) ((@replace_Znth Int) (i) (((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int)))) ((pp_values ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.full pre (n + 1) pre_values)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pp i i (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (int64Array.full pp (i + 1) ((@replace_Znth Int) (i) (((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int)))) ((pp_values ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.full pre (n + 1) pre_values)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pp i i (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg pp (0 : Int) (i + 1) (pp_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pp i i (n + 1))
|--
  “ (((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int)))) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg pp (0 : Int) (i + 1) (pp_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pp i i (n + 1))
|--
  “ (((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int)))) ”
)

noncomputable def solver_safety_wit_50_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg pp (0 : Int) (i + 1) (pp_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pp i i (n + 1))
|--
  “ (((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_50_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg pp (0 : Int) (i + 1) (pp_values ++ (old_next :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pp i i (n + 1))
|--
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int)))) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg pp (0 : Int) i pp_values)
  ** (((pp + (i * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape pp i i (n + 1))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg pp (0 : Int) i pp_values)
  ** (((pp + (i * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape pp i i (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH9 : (VowelPrefixCounts text pre_values)) (PreH10 : (PrefixCountTotals pre_values pp_values)) ,
  ((( &( "L" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full pp (n + 1) pp_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full pp (n + 1) pp_values)
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int)))) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full pp (n + 1) pp_values)
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int)))) ”
)

noncomputable def solver_safety_wit_54_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full pp (n + 1) pp_values)
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_54_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full pp (n + 1) pp_values)
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ ((-9223372036854775808) <= ((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int)))) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** (int64Array.full pp (n + 1) pp_values)
  ** ((( &( "hi" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ ((L - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (L - 1)) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** (int64Array.full pp (n + 1) pp_values)
  ** ((( &( "hi" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  ((( &( "lo" ) )) # Int64 |->_)
  ** (int64Array.full pp (n + 1) pp_values)
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int)))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ ((n - L) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - L)) ”

noncomputable def solver_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full pp (n + 1) pp_values)
  ** ((( &( "lo" ) )) # Int64 |-> ((Znth (n - L) pp_values (0 : Int))))
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int)))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ ((L - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (L - 1)) ”

noncomputable def solver_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full pp (n + 1) pp_values)
  ** ((( &( "lo" ) )) # Int64 |-> ((Znth (n - L) pp_values (0 : Int))))
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int)))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full pp (n + 1) pp_values)
  ** ((( &( "lo" ) )) # Int64 |-> ((Znth (n - L) pp_values (0 : Int))))
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int)))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ ((((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int)))) ”
) ∨
(
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full pp (n + 1) pp_values)
  ** ((( &( "lo" ) )) # Int64 |-> ((Znth (n - L) pp_values (0 : Int))))
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int)))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ ((((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int)))) ”
)

noncomputable def solver_safety_wit_60_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full pp (n + 1) pp_values)
  ** ((( &( "lo" ) )) # Int64 |-> ((Znth (n - L) pp_values (0 : Int))))
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int)))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ ((((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_60_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full pp (n + 1) pp_values)
  ** ((( &( "lo" ) )) # Int64 |-> ((Znth (n - L) pp_values (0 : Int))))
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** ((( &( "hi" ) )) # Int64 |-> (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int)))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ ((-9223372036854775808) <= (((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int)))) ”

noncomputable def solver_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full term ((L - 1) + 1) ((@replace_Znth Int) ((L - 1)) ((((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int)))) ((terms ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.full pp (n + 1) pp_values)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ ((L + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (L + 1)) ”

noncomputable def solver_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full term ((L - 1) + 1) ((@replace_Znth Int) ((L - 1)) ((((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int)))) ((terms ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.full pp (n + 1) pp_values)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "term" ) )) # Ptr |-> (term))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "pp" ) )) # Ptr |-> (pp))
  ** ((( &( "L" ) )) # Int |-> (L))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full_shape pre (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX old_pre0 : Int,
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (old_pre0))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) ,
  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = ((0 : Int) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((0 : Int) + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((0 : Int) + 1) pre_values)
  ** (int64Array.seg_shape pre ((0 : Int) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) ,
forall (PreH1 : ((0 : Int) <= 9223372036854775807)) (PreH2 : ((0 : Int) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) ,
  (int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = ((0 : Int) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((0 : Int) + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((0 : Int) + 1) pre_values)
  ** (int64Array.seg_shape pre ((0 : Int) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) (i + 1) pre_values)
  ** (int64Array.seg_shape pre (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int), EX old_next : Int,
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) (i + 1) pre_values_2)
  ** (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape term n)
  ** (int64Array.full_shape pp (n + 1))
|--
  (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
)

noncomputable def solver_entail_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape term n)
  ** (int64Array.full_shape pp (n + 1))
|--
  (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
)

noncomputable def solver_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
)

noncomputable def solver_entail_wit_4_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
)

noncomputable def solver_entail_wit_4_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
)

noncomputable def solver_entail_wit_4_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + 1)) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
)

noncomputable def solver_entail_wit_4_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int))) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int)) + (0 : Int))) ((pre_values ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = ((i + 1) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((i + 1) + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) pre_values_2)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) (i + 1) pre_values)
  ** (int64Array.seg_shape pre (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  EX pre_values_2 : (List Int), EX old_pp0 : Int,
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) pre_values_2 (0 : Int))))
  ** (int64Array.missing_i pre (0 : Int) (0 : Int) (n + 1) pre_values_2)
  ** (((pp + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (old_pp0))
  ** (int64Array.missing_i_shape pp (0 : Int) (0 : Int) (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.missing_i_shape pp (0 : Int) (0 : Int) (n + 1))
  ** (int64Array.missing_i pre (0 : Int) (0 : Int) (i + 1) pre_values)
  ** (int64Array.full_shape term n)
|--
  EX pre_values_2 : (List Int),
  “ ((Znth (0 : Int) pre_values_2 (0 : Int)) = (Znth ((0 : Int) - (0 : Int)) pre_values (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ”
  &&  (int64Array.full_shape term n)
  ** (int64Array.missing_i pre (0 : Int) (0 : Int) (n + 1) pre_values_2)
  ** (int64Array.missing_i_shape pp (0 : Int) (0 : Int) (n + 1))
)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH7 : (VowelPrefixCounts text pre_values)) ,
  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) pre_values (0 : Int))))
  ** (int64Array.missing_i pre (0 : Int) (0 : Int) (n + 1) pre_values)
  ** (((pp + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) pre_values (0 : Int))))
  ** (int64Array.missing_i_shape pp (0 : Int) (0 : Int) (n + 1))
|--
  EX pre_values_2 : (List Int), EX pp_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (((@Zlength Int) (pp_values)) = 1) ” &&
  “ ((Znth (0 : Int) pp_values (0 : Int)) = (Znth (0 : Int) pre_values_2 (0 : Int))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg pp (0 : Int) 1 pp_values)
  ** (int64Array.seg_shape pp 1 (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) ,
forall (PreH1 : ((Znth (0 : Int) pre_values (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (0 : Int) pre_values (0 : Int)) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH9 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.full_shape term n)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) pre_values (0 : Int))))
  ** (int64Array.missing_i pre (0 : Int) (0 : Int) (n + 1) pre_values)
  ** (((pp + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) pre_values (0 : Int))))
  ** (int64Array.missing_i_shape pp (0 : Int) (0 : Int) (n + 1))
|--
  EX pre_values_2 : (List Int), EX pp_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ (((@Zlength Int) (pp_values)) = 1) ” &&
  “ ((Znth (0 : Int) pp_values (0 : Int)) = (Znth (0 : Int) pre_values_2 (0 : Int))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values) ”
  &&  (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg pp (0 : Int) 1 pp_values)
  ** (int64Array.seg_shape pp 1 (n + 1))
)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH7 : (((@Zlength Int) (pp_values)) = 1)) (PreH8 : ((Znth (0 : Int) pp_values (0 : Int)) = (Znth (0 : Int) pre_values (0 : Int)))) (PreH9 : (VowelPrefixCounts text pre_values)) (PreH10 : (PrefixCountTotals pre_values pp_values)) ,
  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg pp (0 : Int) 1 pp_values)
  ** (int64Array.seg_shape pp 1 (n + 1))
|--
  EX pre_values_2 : (List Int), EX pp_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg pp (0 : Int) 1 pp_values_2)
  ** (int64Array.seg_shape pp 1 (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (pre_values : (List Int)) (pp_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH7 : (((@Zlength Int) (pp_values)) = 1)) (PreH8 : ((Znth (0 : Int) pp_values (0 : Int)) = (Znth (0 : Int) pre_values (0 : Int)))) (PreH9 : (VowelPrefixCounts text pre_values)) (PreH10 : (PrefixCountTotals pre_values pp_values)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (pre_values : (List Int)) (pp_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH7 : (((@Zlength Int) (pp_values)) = 1)) (PreH8 : ((Znth (0 : Int) pp_values (0 : Int)) = (Znth (0 : Int) pre_values (0 : Int)))) (PreH9 : (VowelPrefixCounts text pre_values)) (PreH10 : (PrefixCountTotals pre_values pp_values)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : (VowelPrefixCounts text pre_values)) (PreH13 : (PrefixCountTotals pre_values pp_values)) ,
  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg pp (0 : Int) i pp_values)
  ** (int64Array.seg_shape pp i (n + 1))
|--
  EX pre_values_2 : (List Int), EX pp_values_2 : (List Int), EX old_next : Int,
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg pp (0 : Int) i pp_values_2)
  ** (((pp + (i * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape pp i i (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : (VowelPrefixCounts text pre_values)) (PreH13 : (PrefixCountTotals pre_values pp_values)) ,
  (int64Array.seg_shape pp (i + 1) (n + 1))
  ** (int64Array.full_shape term n)
|--
  (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pp i i (n + 1))
)

noncomputable def solver_entail_wit_8_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (term : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : (VowelPrefixCounts text pre_values)) (PreH13 : (PrefixCountTotals pre_values pp_values)) ,
  (int64Array.seg_shape pp (i + 1) (n + 1))
  ** (int64Array.full_shape term n)
|--
  (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pp i i (n + 1))

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (int64Array.full pp (i + 1) ((@replace_Znth Int) (i) (((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int)))) ((pp_values ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pp i i (n + 1))
|--
  EX pre_values_2 : (List Int), EX pp_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.seg pp (0 : Int) (i + 1) pp_values_2)
  ** (int64Array.seg_shape pp (i + 1) (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (int64Array.full pp (i + 1) ((@replace_Znth Int) (i) (((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int)) + (Znth i pre_values (0 : Int)))) ((pp_values ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pp i i (n + 1))
|--
  EX pp_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ (VowelPrefixCounts text pre_values) ” &&
  “ (PrefixCountTotals pre_values pp_values_2) ”
  &&  (int64Array.full_shape term n)
  ** (int64Array.seg pp (0 : Int) (i + 1) pp_values_2)
  ** (int64Array.seg_shape pp (i + 1) (n + 1))
)

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : (VowelPrefixCounts text pre_values)) (PreH13 : (PrefixCountTotals pre_values pp_values)) ,
  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg pp (0 : Int) i pp_values)
  ** (int64Array.seg_shape pp i (n + 1))
|--
  EX pre_values_2 : (List Int), EX pp_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.full pp (n + 1) pp_values_2)
) ∨
(
forall (text : (List Int)) (n : Int) (pre_values : (List Int)) (pp_values : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : (VowelPrefixCounts text pre_values)) (PreH13 : (PrefixCountTotals pre_values pp_values)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (((@Zlength Int) (text)) + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (pre_values : (List Int)) (pp_values : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : (VowelPrefixCounts text pre_values)) (PreH13 : (PrefixCountTotals pre_values pp_values)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (((@Zlength Int) (text)) + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))

noncomputable def solver_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH9 : (VowelPrefixCounts text pre_values)) (PreH10 : (PrefixCountTotals pre_values pp_values)) ,
  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full pp (n + 1) pp_values)
|--
  EX pre_values_2 : (List Int), EX pp_values_2 : (List Int), EX terms : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (terms)) = (1 - 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (1 - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n)))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values_2) ” &&
  “ (PrettyTermPrefix text terms) ”
  &&  (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.full pp (n + 1) pp_values_2)
  ** (int64Array.seg term (0 : Int) (1 - 1) terms)
  ** (int64Array.seg_shape term (1 - 1) n)
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre_values : (List Int)) (pp_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH6 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH9 : (VowelPrefixCounts text pre_values)) (PreH10 : (PrefixCountTotals pre_values pp_values)) ,
  (int64Array.full_shape term n)
|--
  EX terms : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (terms)) = (1 - 1)) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (1 - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n)))) ” &&
  “ (VowelPrefixCounts text pre_values) ” &&
  “ (PrefixCountTotals pre_values pp_values) ” &&
  “ (PrettyTermPrefix text terms) ”
  &&  (int64Array.seg term (0 : Int) (1 - 1) terms)
  ** (int64Array.seg_shape term (1 - 1) n)
)

noncomputable def solver_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (L : Int) ,
forall (PreH1 : (L <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= L)) (PreH7 : (L <= (n + 1))) (PreH8 : (((@Zlength Int) (terms)) = (L - 1))) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH14 : (VowelPrefixCounts text pre_values)) (PreH15 : (PrefixCountTotals pre_values pp_values)) (PreH16 : (PrettyTermPrefix text terms)) ,
  (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full pp (n + 1) pp_values)
  ** (int64Array.seg term (0 : Int) (L - 1) terms)
  ** (int64Array.seg_shape term (L - 1) n)
|--
  EX pre_values_2 : (List Int), EX pp_values_2 : (List Int), EX terms_2 : (List Int), EX old_next : Int,
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= L) ” &&
  “ (L <= n) ” &&
  “ (((@Zlength Int) (terms_2)) = (L - 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms_2 (0 : Int))) ∧ ((Znth k terms_2 (0 : Int)) <= (n * n)))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values_2) ” &&
  “ (PrettyTermPrefix text terms_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.full pp (n + 1) pp_values_2)
  ** (int64Array.seg term (0 : Int) (L - 1) terms_2)
  ** (((term + ((L - 1) * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (L : Int) ,
forall (PreH1 : (L <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= L)) (PreH7 : (L <= (n + 1))) (PreH8 : (((@Zlength Int) (terms)) = (L - 1))) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH14 : (VowelPrefixCounts text pre_values)) (PreH15 : (PrefixCountTotals pre_values pp_values)) (PreH16 : (PrettyTermPrefix text terms)) ,
  (int64Array.seg_shape term ((L - 1) + 1) n)
|--
  (int64Array.missing_i_shape term (L - 1) (L - 1) n)
)

noncomputable def solver_entail_wit_12_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (term : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (L : Int) ,
forall (PreH1 : (L <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= L)) (PreH7 : (L <= (n + 1))) (PreH8 : (((@Zlength Int) (terms)) = (L - 1))) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH14 : (VowelPrefixCounts text pre_values)) (PreH15 : (PrefixCountTotals pre_values pp_values)) (PreH16 : (PrettyTermPrefix text terms)) ,
  (int64Array.seg_shape term ((L - 1) + 1) n)
|--
  (int64Array.missing_i_shape term (L - 1) (L - 1) n)

noncomputable def solver_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full term ((L - 1) + 1) ((@replace_Znth Int) ((L - 1)) ((((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int)))) ((terms ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.full pp (n + 1) pp_values)
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  EX pre_values_2 : (List Int), EX pp_values_2 : (List Int), EX terms_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= (L + 1)) ” &&
  “ ((L + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (terms_2)) = ((L + 1) - 1)) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values_2)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values_2 (0 : Int))) ∧ ((Znth k pp_values_2 (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((L + 1) - 1))) -> (((0 : Int) <= (Znth k terms_2 (0 : Int))) ∧ ((Znth k terms_2 (0 : Int)) <= (n * n)))) ” &&
  “ (VowelPrefixCounts text pre_values_2) ” &&
  “ (PrefixCountTotals pre_values_2 pp_values_2) ” &&
  “ (PrettyTermPrefix text terms_2) ”
  &&  (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values_2)
  ** (int64Array.full pp (n + 1) pp_values_2)
  ** (int64Array.seg term (0 : Int) ((L + 1) - 1) terms_2)
  ** (int64Array.seg_shape term ((L + 1) - 1) n)
) ∨
(
forall (text : (List Int)) (n : Int) (term : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full term ((L - 1) + 1) ((@replace_Znth Int) ((L - 1)) ((((Znth n pp_values (0 : Int)) - (Znth (L - 1) pp_values (0 : Int))) - (Znth (n - L) pp_values (0 : Int)))) ((terms ++ (old_next :: (@List.nil Int))))))
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  EX terms_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= (L + 1)) ” &&
  “ ((L + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (terms_2)) = ((L + 1) - 1)) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((L + 1) - 1))) -> (((0 : Int) <= (Znth k terms_2 (0 : Int))) ∧ ((Znth k terms_2 (0 : Int)) <= (n * n)))) ” &&
  “ (VowelPrefixCounts text pre_values) ” &&
  “ (PrefixCountTotals pre_values pp_values) ” &&
  “ (PrettyTermPrefix text terms_2) ”
  &&  (int64Array.seg term (0 : Int) ((L + 1) - 1) terms_2)
  ** (int64Array.seg_shape term ((L + 1) - 1) n)
)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (L : Int) ,
forall (PreH1 : (L > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= L)) (PreH7 : (L <= (n + 1))) (PreH8 : (((@Zlength Int) (terms)) = (L - 1))) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH14 : (VowelPrefixCounts text pre_values)) (PreH15 : (PrefixCountTotals pre_values pp_values)) (PreH16 : (PrettyTermPrefix text terms)) ,
  (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full pp (n + 1) pp_values)
  ** (int64Array.seg term (0 : Int) (L - 1) terms)
  ** (int64Array.seg_shape term (L - 1) n)
|--
  EX terms_2 : (List Int), EX real_out : R,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_lib.Spec  text real_out) ” &&
  “ (PrettyTerms text terms_2 real_out) ”
  &&  (charArray.full s n text)
  ** (int64Array.full term n terms_2)
  ** (int64Array.full_shape pre (n + 1))
  ** (int64Array.full_shape pp (n + 1))
) ∨
(
forall (text : (List Int)) (n : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (L : Int) ,
forall (PreH1 : (L > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : (1 <= L)) (PreH7 : (L <= (n + 1))) (PreH8 : (((@Zlength Int) (terms)) = (L - 1))) (PreH9 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH10 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH14 : (VowelPrefixCounts text pre_values)) (PreH15 : (PrefixCountTotals pre_values pp_values)) (PreH16 : (PrettyTermPrefix text terms)) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full pp (n + 1) pp_values)
|--
  EX real_out : R,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_lib.Spec  text real_out) ” &&
  “ (PrettyTerms text terms real_out) ”
  &&  (int64Array.full_shape pre (n + 1))
  ** (int64Array.full_shape pp (n + 1))
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH9 : (VowelPrefixCounts text pre_values)) ,
  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) (i + 1) pre_values)
  ** (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i text (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.seg pre (0 : Int) (i + 1) pre_values)
  ** (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((Znth i text (0 : Int)) = 85) ” &&
  “ ((Znth i text (0 : Int)) ≠ 79) ” &&
  “ ((Znth i text (0 : Int)) ≠ 73) ” &&
  “ ((Znth i text (0 : Int)) ≠ 69) ” &&
  “ ((Znth i text (0 : Int)) ≠ 65) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int))))
  ** (int64Array.missing_i pre i (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 85)) (PreH2 : ((Znth i text (0 : Int)) ≠ 79)) (PreH3 : ((Znth i text (0 : Int)) ≠ 73)) (PreH4 : ((Znth i text (0 : Int)) ≠ 69)) (PreH5 : ((Znth i text (0 : Int)) ≠ 65)) (PreH6 : (1 <= n)) (PreH7 : (n <= 500000)) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH14 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((Znth i text (0 : Int)) = 85) ” &&
  “ ((Znth i text (0 : Int)) ≠ 79) ” &&
  “ ((Znth i text (0 : Int)) ≠ 73) ” &&
  “ ((Znth i text (0 : Int)) ≠ 69) ” &&
  “ ((Znth i text (0 : Int)) ≠ 65) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pre (i + 1) (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((Znth i text (0 : Int)) = 73) ” &&
  “ ((Znth i text (0 : Int)) ≠ 69) ” &&
  “ ((Znth i text (0 : Int)) ≠ 65) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int))))
  ** (int64Array.missing_i pre i (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 73)) (PreH2 : ((Znth i text (0 : Int)) ≠ 69)) (PreH3 : ((Znth i text (0 : Int)) ≠ 65)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH12 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((Znth i text (0 : Int)) = 73) ” &&
  “ ((Znth i text (0 : Int)) ≠ 69) ” &&
  “ ((Znth i text (0 : Int)) ≠ 65) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pre (i + 1) (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((Znth i text (0 : Int)) = 65) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int))))
  ** (int64Array.missing_i pre i (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 65)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((Znth i text (0 : Int)) = 65) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pre (i + 1) (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((Znth i text (0 : Int)) = 69) ” &&
  “ ((Znth i text (0 : Int)) ≠ 65) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int))))
  ** (int64Array.missing_i pre i (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 69)) (PreH2 : ((Znth i text (0 : Int)) ≠ 65)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((Znth i text (0 : Int)) = 69) ” &&
  “ ((Znth i text (0 : Int)) ≠ 65) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pre (i + 1) (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((Znth i text (0 : Int)) = 79) ” &&
  “ ((Znth i text (0 : Int)) ≠ 73) ” &&
  “ ((Znth i text (0 : Int)) ≠ 69) ” &&
  “ ((Znth i text (0 : Int)) ≠ 65) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int))))
  ** (int64Array.missing_i pre i (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 79)) (PreH2 : ((Znth i text (0 : Int)) ≠ 73)) (PreH3 : ((Znth i text (0 : Int)) ≠ 69)) (PreH4 : ((Znth i text (0 : Int)) ≠ 65)) (PreH5 : (1 <= n)) (PreH6 : (n <= 500000)) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH13 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((Znth i text (0 : Int)) = 79) ” &&
  “ ((Znth i text (0 : Int)) ≠ 73) ” &&
  “ ((Znth i text (0 : Int)) ≠ 69) ” &&
  “ ((Znth i text (0 : Int)) ≠ 65) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pre (i + 1) (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((Znth i text (0 : Int)) = 89) ” &&
  “ ((Znth i text (0 : Int)) ≠ 85) ” &&
  “ ((Znth i text (0 : Int)) ≠ 79) ” &&
  “ ((Znth i text (0 : Int)) ≠ 73) ” &&
  “ ((Znth i text (0 : Int)) ≠ 69) ” &&
  “ ((Znth i text (0 : Int)) ≠ 65) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int))))
  ** (int64Array.missing_i pre i (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) = 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((Znth i text (0 : Int)) = 89) ” &&
  “ ((Znth i text (0 : Int)) ≠ 85) ” &&
  “ ((Znth i text (0 : Int)) ≠ 79) ” &&
  “ ((Znth i text (0 : Int)) ≠ 73) ” &&
  “ ((Znth i text (0 : Int)) ≠ 69) ” &&
  “ ((Znth i text (0 : Int)) ≠ 65) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pre (i + 1) (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((Znth i text (0 : Int)) ≠ 89) ” &&
  “ ((Znth i text (0 : Int)) ≠ 85) ” &&
  “ ((Znth i text (0 : Int)) ≠ 79) ” &&
  “ ((Znth i text (0 : Int)) ≠ 73) ” &&
  “ ((Znth i text (0 : Int)) ≠ 69) ” &&
  “ ((Znth i text (0 : Int)) ≠ 65) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) (pre_values ++ (old_next :: (@List.nil Int))) (0 : Int))))
  ** (int64Array.missing_i pre i (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : ((Znth i text (0 : Int)) ≠ 89)) (PreH2 : ((Znth i text (0 : Int)) ≠ 85)) (PreH3 : ((Znth i text (0 : Int)) ≠ 79)) (PreH4 : ((Znth i text (0 : Int)) ≠ 73)) (PreH5 : ((Znth i text (0 : Int)) ≠ 69)) (PreH6 : ((Znth i text (0 : Int)) ≠ 65)) (PreH7 : (1 <= n)) (PreH8 : (n <= 500000)) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Int) (pre_values)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH15 : (VowelPrefixCounts text pre_values)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))
|--
  “ ((Znth i text (0 : Int)) ≠ 89) ” &&
  “ ((Znth i text (0 : Int)) ≠ 85) ” &&
  “ ((Znth i text (0 : Int)) ≠ 79) ” &&
  “ ((Znth i text (0 : Int)) ≠ 73) ” &&
  “ ((Znth i text (0 : Int)) ≠ 69) ” &&
  “ ((Znth i text (0 : Int)) ≠ 65) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (pre_values)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ (VowelPrefixCounts text pre_values) ”
  &&  (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pre (i + 1) (0 : Int) ((i + 1) + 1) (pre_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
  ** (int64Array.full_shape pp (n + 1))

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg pp (0 : Int) i pp_values)
  ** (((pp + (i * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape pp i i (n + 1))
|--
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ (VowelPrefixCounts text pre_values) ” &&
  “ (PrefixCountTotals pre_values pp_values) ”
  &&  (((pp + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((i - 1) - (0 : Int)) pp_values (0 : Int))))
  ** (int64Array.missing_i pp (i - 1) (0 : Int) i pp_values)
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (((pp + (i * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape pp i i (n + 1))

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (int64Array.seg pp (0 : Int) (i + 1) (pp_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape pp i i (n + 1))
|--
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ (VowelPrefixCounts text pre_values) ” &&
  “ (PrefixCountTotals pre_values pp_values) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |-> ((Znth i pre_values (0 : Int))))
  ** (int64Array.missing_i pre i (0 : Int) (n + 1) pre_values)
  ** (int64Array.seg pp (0 : Int) (i + 1) (pp_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pp i i (n + 1))

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH8 : (((@Zlength Int) (pp_values)) = i)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH11 : (VowelPrefixCounts text pre_values)) (PreH12 : (PrefixCountTotals pre_values pp_values)) ,
  (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg pp (0 : Int) (i + 1) (pp_values ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pp i i (n + 1))
|--
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ (VowelPrefixCounts text pre_values) ” &&
  “ (PrefixCountTotals pre_values pp_values) ”
  &&  (((pp + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pp i (0 : Int) (i + 1) (pp_values ++ (old_next :: (@List.nil Int))))
  ** (int64Array.full pre (n + 1) pre_values)
  ** (charArray.full s n text)
  ** (int64Array.full_shape term n)
  ** (int64Array.missing_i_shape pp i i (n + 1))

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.full pp (n + 1) pp_values)
  ** (int64Array.seg term (0 : Int) (L - 1) terms)
  ** (((term + ((L - 1) * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= L) ” &&
  “ (L <= n) ” &&
  “ (((@Zlength Int) (terms)) = (L - 1)) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n)))) ” &&
  “ (VowelPrefixCounts text pre_values) ” &&
  “ (PrefixCountTotals pre_values pp_values) ” &&
  “ (PrettyTermPrefix text terms) ”
  &&  (((pp + (n * sizeof(INT64)))) # Int64 |-> ((Znth n pp_values (0 : Int))))
  ** (int64Array.missing_i pp n (0 : Int) (n + 1) pp_values)
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.seg term (0 : Int) (L - 1) terms)
  ** (((term + ((L - 1) * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** (int64Array.full pp (n + 1) pp_values)
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= L) ” &&
  “ (L <= n) ” &&
  “ (((@Zlength Int) (terms)) = (L - 1)) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n)))) ” &&
  “ (VowelPrefixCounts text pre_values) ” &&
  “ (PrefixCountTotals pre_values pp_values) ” &&
  “ (PrettyTermPrefix text terms) ”
  &&  (((pp + ((L - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (L - 1) pp_values (0 : Int))))
  ** (int64Array.missing_i pp (L - 1) (0 : Int) (n + 1) pp_values)
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full pp (n + 1) pp_values)
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= L) ” &&
  “ (L <= n) ” &&
  “ (((@Zlength Int) (terms)) = (L - 1)) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n)))) ” &&
  “ (VowelPrefixCounts text pre_values) ” &&
  “ (PrefixCountTotals pre_values pp_values) ” &&
  “ (PrettyTermPrefix text terms) ”
  &&  (((pp + ((n - L) * sizeof(INT64)))) # Int64 |-> ((Znth (n - L) pp_values (0 : Int))))
  ** (int64Array.missing_i pp (n - L) (0 : Int) (n + 1) pp_values)
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (term : Int) (pre : Int) (pp : Int) (pre_values : (List Int)) (pp_values : (List Int)) (terms : (List Int)) (old_next : Int) (L : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : (n = ((@Zlength Int) (text)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90)))) (PreH5 : (1 <= L)) (PreH6 : (L <= n)) (PreH7 : (((@Zlength Int) (terms)) = (L - 1))) (PreH8 : (((@Zlength Int) (pre_values)) = (n + 1))) (PreH9 : (((@Zlength Int) (pp_values)) = (n + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n))))) (PreH13 : (VowelPrefixCounts text pre_values)) (PreH14 : (PrefixCountTotals pre_values pp_values)) (PreH15 : (PrettyTermPrefix text terms)) ,
  (int64Array.full pp (n + 1) pp_values)
  ** (int64Array.seg term (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)
|--
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((65 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 90))) ” &&
  “ (1 <= L) ” &&
  “ (L <= n) ” &&
  “ (((@Zlength Int) (terms)) = (L - 1)) ” &&
  “ (((@Zlength Int) (pre_values)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pp_values)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= k))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((0 : Int) <= (Znth k pp_values (0 : Int))) ∧ ((Znth k pp_values (0 : Int)) <= (Z.quot (k * (k + 1)) 2)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (L - 1))) -> (((0 : Int) <= (Znth k terms (0 : Int))) ∧ ((Znth k terms (0 : Int)) <= (n * n)))) ” &&
  “ (VowelPrefixCounts text pre_values) ” &&
  “ (PrefixCountTotals pre_values pp_values) ” &&
  “ (PrettyTermPrefix text terms) ”
  &&  (((term + ((L - 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i term (L - 1) (0 : Int) ((L - 1) + 1) (terms ++ (old_next :: (@List.nil Int))))
  ** (int64Array.full pp (n + 1) pp_values)
  ** (charArray.full s n text)
  ** (int64Array.full pre (n + 1) pre_values)
  ** (int64Array.missing_i_shape term (L - 1) (L - 1) n)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
  proof_of_solver_safety_wit_35 : solver_safety_wit_35 (programVariables := programVariables)
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
  proof_of_solver_safety_wit_37 : solver_safety_wit_37 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
  proof_of_solver_safety_wit_40 : solver_safety_wit_40 (programVariables := programVariables)
  proof_of_solver_safety_wit_41 : solver_safety_wit_41 (programVariables := programVariables)
  proof_of_solver_safety_wit_42 : solver_safety_wit_42 (programVariables := programVariables)
  proof_of_solver_safety_wit_43 : solver_safety_wit_43 (programVariables := programVariables)
  proof_of_solver_safety_wit_44 : solver_safety_wit_44 (programVariables := programVariables)
  proof_of_solver_safety_wit_45 : solver_safety_wit_45 (programVariables := programVariables)
  proof_of_solver_safety_wit_46 : solver_safety_wit_46 (programVariables := programVariables)
  proof_of_solver_safety_wit_47 : solver_safety_wit_47 (programVariables := programVariables)
  proof_of_solver_safety_wit_48 : solver_safety_wit_48 (programVariables := programVariables)
  proof_of_solver_safety_wit_49 : solver_safety_wit_49 (programVariables := programVariables)
  proof_of_solver_safety_wit_51 : solver_safety_wit_51 (programVariables := programVariables)
  proof_of_solver_safety_wit_52 : solver_safety_wit_52 (programVariables := programVariables)
  proof_of_solver_safety_wit_53 : solver_safety_wit_53 (programVariables := programVariables)
  proof_of_solver_safety_wit_55 : solver_safety_wit_55 (programVariables := programVariables)
  proof_of_solver_safety_wit_56 : solver_safety_wit_56 (programVariables := programVariables)
  proof_of_solver_safety_wit_57 : solver_safety_wit_57 (programVariables := programVariables)
  proof_of_solver_safety_wit_58 : solver_safety_wit_58 (programVariables := programVariables)
  proof_of_solver_safety_wit_59 : solver_safety_wit_59 (programVariables := programVariables)
  proof_of_solver_safety_wit_61 : solver_safety_wit_61 (programVariables := programVariables)
  proof_of_solver_safety_wit_62 : solver_safety_wit_62 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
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
  proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_50 : solver_safety_wit_50 (programVariables := programVariables)
  proof_of_solver_safety_wit_54 : solver_safety_wit_54 (programVariables := programVariables)
  proof_of_solver_safety_wit_60 : solver_safety_wit_60 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_4 : solver_entail_wit_4_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_5 : solver_entail_wit_4_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_6 : solver_entail_wit_4_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_7 : solver_entail_wit_4_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_11 : solver_entail_wit_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_12 : solver_entail_wit_12 (programVariables := programVariables)
  proof_of_solver_entail_wit_13 : solver_entail_wit_13 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_goal
