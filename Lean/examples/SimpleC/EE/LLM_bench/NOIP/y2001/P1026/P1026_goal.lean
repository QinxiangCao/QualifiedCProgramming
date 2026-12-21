import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program
import SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program_spec
import SimpleC.EE.LLM_bench.NOIP.y2001.P1026.p1026_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program
open SimpleC.EE.LLM_bench.NOIP.y2001.P1026.p1026_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P1026_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def max_words_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (initial_ending_cells : (List (Option Int))) (initial_cnt_cells : (List (Option Int))) (initial_dp_cells : (List (Option Int))) (n : Int) (k : Int) (s : Int) (text : Int) (words : Int) (lengths : Int) (ending : Int) (cnt : Int) (dp : Int) ,
forall (PreH1 : (n = input_n)) (PreH2 : (k = input_k)) (PreH3 : (s = input_s)) (PreH4 : (text = input_text)) (PreH5 : (words = input_words)) (PreH6 : (lengths = input_lengths)) (PreH7 : (ending = input_ending)) (PreH8 : (cnt = input_cnt)) (PreH9 : (dp = input_dp)) (PreH10 : (2 <= input_k)) (PreH11 : (input_k <= 40)) (PreH12 : (1 <= input_s)) (PreH13 : (input_s <= 6)) (PreH14 : (1 <= input_n)) (PreH15 : (input_n <= 200)) (PreH16 : (input_k <= input_n)) (PreH17 : (((@Zlength Int) (text_l)) = input_n)) (PreH18 : (((@Zlength Int) (lengths_l)) = input_s)) (PreH19 : (((@Zlength Int) (words_l)) = (201 * input_s))) (PreH20 : forall (character_index : Int), ((((0 : Int) <= character_index) ∧ (character_index < input_n)) -> (((0 : Int) <= ((@Znth Int) (character_index) (text_l) ((0 : Int)))) ∧ (((@Znth Int) (character_index) (text_l) ((0 : Int))) <= 25)))) (PreH21 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> (((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)) ∧ forall (character_index : Int), (((((0 : Int) <= character_index) ∧ (character_index < ((@Znth Int) (word_index) (lengths_l) ((0 : Int))))) ∧ (character_index < 200)) -> (((0 : Int) <= ((@Znth Int) (((word_index * 201) + character_index)) (words_l) ((0 : Int)))) ∧ (((@Znth Int) (((word_index * 201) + character_index)) (words_l) ((0 : Int))) <= 25)))))) (PreH22 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) initial_ending_cells)) (PreH23 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) initial_cnt_cells)) (PreH24 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) initial_dp_cells)) ,
  ((( &( "q" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "text" ) )) # Ptr |-> (text))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_ending 200 initial_ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) initial_cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) initial_dp_cells)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_words_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_i < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i <= input_n)) (PreH11 : (((@Zlength Int) (ending_values)) = live_i)) (PreH12 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) (PreH15 : (MixedPrefixCells ending_cells ending_values live_i)) (PreH16 : (EarliestEndPrefix text_l words_l lengths_l ending_values live_i)) ,
  (intArray.mixed_full input_ending 200 ((@replace_Znth (Option Int)) (live_i) (((@Option.some Int) (input_n))) (ending_cells)))
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_words_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_w < input_s)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w <= input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH16 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH17 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH18 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_lengths input_s lengths_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |-> ((Znth live_w lengths_l (0 : Int))))
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (201 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 201) ”

noncomputable def max_words_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth live_w lengths_l (0 : Int)) ≠ 201)) (PreH2 : (live_w < input_s)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : ((0 : Int) <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : ((0 : Int) <= live_w)) (PreH13 : (live_w <= input_s)) (PreH14 : (((@Zlength Int) (ending_values)) = live_i)) (PreH15 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH16 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH17 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH18 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_lengths input_s lengths_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |-> ((Znth live_w lengths_l (0 : Int))))
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ ((input_n - live_i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (input_n - live_i)) ”

noncomputable def max_words_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth live_w lengths_l (0 : Int)) <= (input_n - live_i))) (PreH2 : ((Znth live_w lengths_l (0 : Int)) ≠ 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH18 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH21 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_lengths input_s lengths_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |-> ((Znth live_w lengths_l (0 : Int))))
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth live_w lengths_l (0 : Int)) <= (input_n - live_i))) (PreH2 : ((Znth live_w lengths_l (0 : Int)) ≠ 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH18 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH21 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_lengths input_s lengths_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |-> ((Znth live_w lengths_l (0 : Int))))
  ** ((( &( "ok" ) )) # Int |-> (1))
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_words_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : ((0 : Int) <= live_i)) (PreH9 : (live_i < input_n)) (PreH10 : ((0 : Int) <= live_w)) (PreH11 : (live_w < input_s)) (PreH12 : (((@Zlength Int) (ending_values)) = live_i)) (PreH13 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH14 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH15 : (1 <= live_len)) (PreH16 : (live_len <= (input_n - live_i))) (PreH17 : (live_ok = 1)) (PreH18 : ((0 : Int) <= live_j)) (PreH19 : (live_j < live_len)) (PreH20 : ((0 : Int) <= (live_i + live_j))) (PreH21 : ((live_i + live_j) < input_n)) (PreH22 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH23 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (((live_w * 201) + live_j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((live_w * 201) + live_j)) ”

noncomputable def max_words_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : ((0 : Int) <= live_i)) (PreH9 : (live_i < input_n)) (PreH10 : ((0 : Int) <= live_w)) (PreH11 : (live_w < input_s)) (PreH12 : (((@Zlength Int) (ending_values)) = live_i)) (PreH13 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH14 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH15 : (1 <= live_len)) (PreH16 : (live_len <= (input_n - live_i))) (PreH17 : (live_ok = 1)) (PreH18 : ((0 : Int) <= live_j)) (PreH19 : (live_j < live_len)) (PreH20 : ((0 : Int) <= (live_i + live_j))) (PreH21 : ((live_i + live_j) < input_n)) (PreH22 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH23 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ ((live_w * 201) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_w * 201)) ”

noncomputable def max_words_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : ((0 : Int) <= live_i)) (PreH9 : (live_i < input_n)) (PreH10 : ((0 : Int) <= live_w)) (PreH11 : (live_w < input_s)) (PreH12 : (((@Zlength Int) (ending_values)) = live_i)) (PreH13 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH14 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH15 : (1 <= live_len)) (PreH16 : (live_len <= (input_n - live_i))) (PreH17 : (live_ok = 1)) (PreH18 : ((0 : Int) <= live_j)) (PreH19 : (live_j < live_len)) (PreH20 : ((0 : Int) <= (live_i + live_j))) (PreH21 : ((live_i + live_j) < input_n)) (PreH22 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH23 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ ((live_i + live_j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_i + live_j)) ”

noncomputable def max_words_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : ((0 : Int) <= live_i)) (PreH9 : (live_i < input_n)) (PreH10 : ((0 : Int) <= live_w)) (PreH11 : (live_w < input_s)) (PreH12 : (((@Zlength Int) (ending_values)) = live_i)) (PreH13 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH14 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH15 : (1 <= live_len)) (PreH16 : (live_len <= (input_n - live_i))) (PreH17 : (live_ok = 1)) (PreH18 : ((0 : Int) <= live_j)) (PreH19 : (live_j < live_len)) (PreH20 : ((0 : Int) <= (live_i + live_j))) (PreH21 : ((live_i + live_j) < input_n)) (PreH22 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH23 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (201 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 201) ”

noncomputable def max_words_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_i + live_j) text_l (0 : Int)) ≠ (Znth ((live_w * 201) + live_j) words_l (0 : Int)))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i))) (PreH18 : (live_ok = 1)) (PreH19 : ((0 : Int) <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : ((0 : Int) <= (live_i + live_j))) (PreH22 : ((live_i + live_j) < input_n)) (PreH23 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH24 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH25 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH26 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH30 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_words_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_i + live_j) text_l (0 : Int)) = (Znth ((live_w * 201) + live_j) words_l (0 : Int)))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i))) (PreH18 : (live_ok = 1)) (PreH19 : ((0 : Int) <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : ((0 : Int) <= (live_i + live_j))) (PreH22 : ((live_i + live_j) < input_n)) (PreH23 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH24 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH25 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH26 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH30 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ ((live_j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_j + 1)) ”

noncomputable def max_words_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_i + live_j) text_l (0 : Int)) = (Znth ((live_w * 201) + live_j) words_l (0 : Int)))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i))) (PreH18 : (live_ok = 1)) (PreH19 : ((0 : Int) <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : ((0 : Int) <= (live_i + live_j))) (PreH22 : ((live_i + live_j) < input_n)) (PreH23 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH24 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH25 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH26 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH30 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_ok ≠ (0 : Int))) (PreH2 : (live_j >= live_len)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : ((0 : Int) <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : ((0 : Int) <= live_w)) (PreH13 : (live_w < input_s)) (PreH14 : (((@Zlength Int) (ending_values)) = live_i)) (PreH15 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH16 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH17 : (1 <= live_len)) (PreH18 : (live_len <= (input_n - live_i))) (PreH19 : (live_ok = 1)) (PreH20 : ((0 : Int) <= live_j)) (PreH21 : (live_j <= live_len)) (PreH22 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH23 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH24 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH25 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH26 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH27 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (((live_i + live_len) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((live_i + live_len) - 1)) ”

noncomputable def max_words_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_ok ≠ (0 : Int))) (PreH2 : (live_j >= live_len)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : ((0 : Int) <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : ((0 : Int) <= live_w)) (PreH13 : (live_w < input_s)) (PreH14 : (((@Zlength Int) (ending_values)) = live_i)) (PreH15 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH16 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH17 : (1 <= live_len)) (PreH18 : (live_len <= (input_n - live_i))) (PreH19 : (live_ok = 1)) (PreH20 : ((0 : Int) <= live_j)) (PreH21 : (live_j <= live_len)) (PreH22 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH23 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH24 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH25 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH26 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH27 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ ((live_i + live_len) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_i + live_len)) ”

noncomputable def max_words_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_ok ≠ (0 : Int))) (PreH2 : (live_j >= live_len)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : ((0 : Int) <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : ((0 : Int) <= live_w)) (PreH13 : (live_w < input_s)) (PreH14 : (((@Zlength Int) (ending_values)) = live_i)) (PreH15 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH16 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH17 : (1 <= live_len)) (PreH18 : (live_len <= (input_n - live_i))) (PreH19 : (live_ok = 1)) (PreH20 : ((0 : Int) <= live_j)) (PreH21 : (live_j <= live_len)) (PreH22 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH23 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH24 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH25 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH26 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH27 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_ok = (0 : Int))) (PreH2 : (live_j >= live_len)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : ((0 : Int) <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : ((0 : Int) <= live_w)) (PreH13 : (live_w < input_s)) (PreH14 : (((@Zlength Int) (ending_values)) = live_i)) (PreH15 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH16 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH17 : (1 <= live_len)) (PreH18 : (live_len <= (input_n - live_i))) (PreH19 : (live_ok = 1)) (PreH20 : ((0 : Int) <= live_j)) (PreH21 : (live_j <= live_len)) (PreH22 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH23 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH24 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH25 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH26 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH27 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ False ”

noncomputable def max_words_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) < current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (((live_i + live_len) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((live_i + live_len) - 1)) ”

noncomputable def max_words_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) < current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ ((live_i + live_len) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_i + live_len)) ”

noncomputable def max_words_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) < current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) < current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (((live_i + live_len) - 1)))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ ((live_w + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_w + 1)) ”

noncomputable def max_words_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) < current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (((live_i + live_len) - 1)))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_i + live_j) text_l (0 : Int)) ≠ (Znth ((live_w * 201) + live_j) words_l (0 : Int)))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i))) (PreH18 : (live_ok = 1)) (PreH19 : ((0 : Int) <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : ((0 : Int) <= (live_i + live_j))) (PreH22 : ((live_i + live_j) < input_n)) (PreH23 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH24 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH25 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH26 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH30 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ ((live_w + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_w + 1)) ”

noncomputable def max_words_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_i + live_j) text_l (0 : Int)) ≠ (Znth ((live_w * 201) + live_j) words_l (0 : Int)))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i))) (PreH18 : (live_ok = 1)) (PreH19 : ((0 : Int) <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : ((0 : Int) <= (live_i + live_j))) (PreH22 : ((live_i + live_j) < input_n)) (PreH23 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH24 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH25 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH26 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH30 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) >= current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ ((live_w + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_w + 1)) ”

noncomputable def max_words_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) >= current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth live_w lengths_l (0 : Int)) = 201)) (PreH2 : (live_w < input_s)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : ((0 : Int) <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : ((0 : Int) <= live_w)) (PreH13 : (live_w <= input_s)) (PreH14 : (((@Zlength Int) (ending_values)) = live_i)) (PreH15 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH16 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH17 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH18 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_lengths input_s lengths_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |-> ((Znth live_w lengths_l (0 : Int))))
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ ((live_w + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_w + 1)) ”

noncomputable def max_words_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth live_w lengths_l (0 : Int)) = 201)) (PreH2 : (live_w < input_s)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : ((0 : Int) <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : ((0 : Int) <= live_w)) (PreH13 : (live_w <= input_s)) (PreH14 : (((@Zlength Int) (ending_values)) = live_i)) (PreH15 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH16 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH17 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH18 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_lengths input_s lengths_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |-> ((Znth live_w lengths_l (0 : Int))))
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth live_w lengths_l (0 : Int)) > (input_n - live_i))) (PreH2 : ((Znth live_w lengths_l (0 : Int)) ≠ 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH18 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH21 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_lengths input_s lengths_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |-> ((Znth live_w lengths_l (0 : Int))))
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ ((live_w + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_w + 1)) ”

noncomputable def max_words_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth live_w lengths_l (0 : Int)) > (input_n - live_i))) (PreH2 : ((Znth live_w lengths_l (0 : Int)) ≠ 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH18 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH21 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_lengths input_s lengths_l)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |-> ((Znth live_w lengths_l (0 : Int))))
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_w >= input_s)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w <= input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH16 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH17 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH18 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ ((live_i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_i + 1)) ”

noncomputable def max_words_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_w >= input_s)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w <= input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH16 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH17 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH18 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "w" ) )) # Int |-> (live_w))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_i >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i <= input_n)) (PreH11 : (((@Zlength Int) (ending_values)) = live_i)) (PreH12 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) (PreH15 : (MixedPrefixCells ending_cells ending_values live_i)) (PreH16 : (EarliestEndPrefix text_l words_l lengths_l ending_values live_i)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_words_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (((@Zlength Int) (ending_values)) = input_n)) (PreH9 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH10 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH11 : ((0 : Int) <= live_l)) (PreH12 : (live_l <= 201)) (PreH13 : (CountZeroInit cnt_cells live_l (0 : Int))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (201 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 201) ”

noncomputable def max_words_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_l < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l <= 201)) (PreH14 : (CountZeroInit cnt_cells live_l (0 : Int))) (PreH15 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_words_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (((@Zlength Int) (ending_values)) = input_n)) (PreH9 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH10 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH11 : ((0 : Int) <= live_l)) (PreH12 : (live_l < 201)) (PreH13 : ((0 : Int) <= live_r)) (PreH14 : (live_r <= 201)) (PreH15 : (CountZeroInit cnt_cells live_l live_r)) (PreH16 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (201 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 201) ”

noncomputable def max_words_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_l + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_l + 1)) ”

noncomputable def max_words_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_cnt (201 * 201) ((@replace_Znth (Option Int)) (((live_l * 201) + live_r)) (((@Option.some Int) ((0 : Int)))) (cnt_cells)))
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_r + 1)) ”

noncomputable def max_words_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_cnt (201 * 201) ((@replace_Znth (Option Int)) (((live_l * 201) + live_r)) (((@Option.some Int) ((0 : Int)))) (cnt_cells)))
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((live_l * 201) + live_r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((live_l * 201) + live_r)) ”

noncomputable def max_words_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_l * 201) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_l * 201)) ”

noncomputable def max_words_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (201 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 201) ”

noncomputable def max_words_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_words_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_l >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l <= 201)) (PreH14 : (CountZeroInit cnt_cells live_l (0 : Int))) (PreH15 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((input_n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (input_n - 1)) ”

noncomputable def max_words_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_l >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l <= 201)) (PreH14 : (CountZeroInit cnt_cells live_l (0 : Int))) (PreH15 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (((@Zlength Int) (ending_values)) = input_n)) (PreH9 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH10 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH11 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH12 : ((-1) <= live_l)) (PreH13 : (live_l <= (input_n - 1))) (PreH14 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l)) (PreH15 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH16 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_words_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((0 : Int) <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH18 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((((live_l + 1) * 201) + live_r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((live_l + 1) * 201) + live_r)) ”

noncomputable def max_words_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((0 : Int) <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH18 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((live_l + 1) * 201) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((live_l + 1) * 201)) ”

noncomputable def max_words_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((0 : Int) <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH18 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_l + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_l + 1)) ”

noncomputable def max_words_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((0 : Int) <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH18 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((0 : Int) <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH18 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (201 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 201) ”

noncomputable def max_words_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)) ”
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)) ”
)

noncomputable def max_words_safety_wit_53_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def max_words_safety_wit_53_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((INT_MIN) <= ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)) ”

noncomputable def max_words_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((live_l * 201) + live_r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((live_l * 201) + live_r)) ”

noncomputable def max_words_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((live_l * 201) + live_r) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((live_l * 201) + live_r)) ”

noncomputable def max_words_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_l * 201) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_l * 201)) ”

noncomputable def max_words_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_l * 201) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_l * 201)) ”

noncomputable def max_words_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (201 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 201) ”

noncomputable def max_words_safety_wit_60 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (201 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 201) ”

noncomputable def max_words_safety_wit_61 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_cnt (201 * 201) ((@replace_Znth Int) (((live_l * 201) + live_r)) (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)) (cnt_values)))
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_r + 1)) ”

noncomputable def max_words_safety_wit_62 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_cnt (201 * 201) ((@replace_Znth Int) (((live_l * 201) + live_r)) (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)) (cnt_values)))
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_63 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_cnt (201 * 201) ((@replace_Znth Int) (((live_l * 201) + live_r)) ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))) (cnt_values)))
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_r + 1)) ”

noncomputable def max_words_safety_wit_64 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_cnt (201 * 201) ((@replace_Znth Int) (((live_l * 201) + live_r)) ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))) (cnt_values)))
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))))
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_65 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((0 : Int) <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH18 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_l - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_l - 1)) ”

noncomputable def max_words_safety_wit_66 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((0 : Int) <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH18 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_67 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_l < (0 : Int))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l)) (PreH16 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "l" ) )) # Int |-> (live_l))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_words_safety_wit_68 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (((@Zlength Int) (ending_values)) = input_n)) (PreH9 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH10 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH11 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH12 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH13 : ((0 : Int) <= live_i)) (PreH14 : (live_i <= 201)) (PreH15 : (DPZeroInit dp_cells live_i (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (201 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 201) ”

noncomputable def max_words_safety_wit_69 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_i < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i <= 201)) (PreH16 : (DPZeroInit dp_cells live_i (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_words_safety_wit_70 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (((@Zlength Int) (ending_values)) = input_n)) (PreH9 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH10 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH11 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH12 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH13 : ((0 : Int) <= live_i)) (PreH14 : (live_i < 201)) (PreH15 : ((0 : Int) <= live_j)) (PreH16 : (live_j <= 41)) (PreH17 : (DPZeroInit dp_cells live_i live_j)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (41 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 41) ”

noncomputable def max_words_safety_wit_71 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j >= 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_i + 1)) ”

noncomputable def max_words_safety_wit_72 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j >= 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_73 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  (intArray.mixed_full input_dp (201 * 41) ((@replace_Znth (Option Int)) (((live_i * 41) + live_j)) (((@Option.some Int) ((0 : Int)))) (dp_cells)))
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_j + 1)) ”

noncomputable def max_words_safety_wit_74 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  (intArray.mixed_full input_dp (201 * 41) ((@replace_Znth (Option Int)) (((live_i * 41) + live_j)) (((@Option.some Int) ((0 : Int)))) (dp_cells)))
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_75 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((live_i * 41) + live_j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((live_i * 41) + live_j)) ”

noncomputable def max_words_safety_wit_76 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_i * 41) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_i * 41)) ”

noncomputable def max_words_safety_wit_77 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (41 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 41) ”

noncomputable def max_words_safety_wit_78 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_words_safety_wit_79 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_i >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i <= 201)) (PreH16 : (DPZeroInit dp_cells live_i (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_80 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_i <= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_words_safety_wit_81 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_i <= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_82 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((((0 : Int) * 201) + live_i) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((0 : Int) * 201) + live_i) - 1)) ”

noncomputable def max_words_safety_wit_83 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((((0 : Int) * 201) + live_i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((0 : Int) * 201) + live_i)) ”

noncomputable def max_words_safety_wit_84 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((0 : Int) * 201) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) * 201)) ”

noncomputable def max_words_safety_wit_85 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_words_safety_wit_86 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (201 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 201) ”

noncomputable def max_words_safety_wit_87 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_88 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p ≠ 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_p - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_p - 1)) ”

noncomputable def max_words_safety_wit_89 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p ≠ 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_90 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (((@Zlength Int) (ending_values)) = input_n)) (PreH9 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH10 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH11 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH12 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH13 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH14 : (2 <= live_p)) (PreH15 : (live_p <= input_k)) (PreH16 : (live_p <= live_i)) (PreH17 : (live_i <= input_n)) (PreH18 : ((live_p - 1) <= live_q)) (PreH19 : (live_q <= live_i)) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH22 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_i - 1)) ”

noncomputable def max_words_safety_wit_91 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (((@Zlength Int) (ending_values)) = input_n)) (PreH9 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH10 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH11 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH12 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH13 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH14 : (2 <= live_p)) (PreH15 : (live_p <= input_k)) (PreH16 : (live_p <= live_i)) (PreH17 : (live_i <= input_n)) (PreH18 : ((live_p - 1) <= live_q)) (PreH19 : (live_q <= live_i)) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH22 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_92 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int)))) ”
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int)))) ”
)

noncomputable def max_words_safety_wit_92_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))) <= INT_MAX) ”

noncomputable def max_words_safety_wit_92_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((INT_MIN) <= ((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int)))) ”

noncomputable def max_words_safety_wit_93 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((((live_q * 201) + live_i) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((live_q * 201) + live_i) - 1)) ”

noncomputable def max_words_safety_wit_94 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((live_q * 201) + live_i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((live_q * 201) + live_i)) ”

noncomputable def max_words_safety_wit_95 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_q * 201) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_q * 201)) ”

noncomputable def max_words_safety_wit_96 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((((live_q * 41) + live_p) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((live_q * 41) + live_p) - 1)) ”

noncomputable def max_words_safety_wit_97 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((live_q * 41) + live_p) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((live_q * 41) + live_p)) ”

noncomputable def max_words_safety_wit_98 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_q * 41) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_q * 41)) ”

noncomputable def max_words_safety_wit_99 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (41 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 41) ”

noncomputable def max_words_safety_wit_100 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_101 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (201 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 201) ”

noncomputable def max_words_safety_wit_102 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_103 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))) > live_best)) (PreH2 : (live_q <= (live_i - 1))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int)))))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int)))))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_q + 1)) ”

noncomputable def max_words_safety_wit_104 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))) > live_best)) (PreH2 : (live_q <= (live_i - 1))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int)))))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int)))))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_105 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))) <= live_best)) (PreH2 : (live_q <= (live_i - 1))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int)))))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_q + 1)) ”

noncomputable def max_words_safety_wit_106 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))) <= live_best)) (PreH2 : (live_q <= (live_i - 1))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int)))))
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_107 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q > (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((live_i * 41) + live_p) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((live_i * 41) + live_p)) ”

noncomputable def max_words_safety_wit_108 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))))
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((live_i * 41) + live_p) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((live_i * 41) + live_p)) ”

noncomputable def max_words_safety_wit_109 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q > (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_i * 41) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_i * 41)) ”

noncomputable def max_words_safety_wit_110 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))))
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_i * 41) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_i * 41)) ”

noncomputable def max_words_safety_wit_111 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))))
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (41 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 41) ”

noncomputable def max_words_safety_wit_112 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q > (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (41 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 41) ”

noncomputable def max_words_safety_wit_113 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (intArray.full input_dp (201 * 41) ((@replace_Znth Int) (((live_i * 41) + live_p)) ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))) (dp_values)))
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))))
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_i + 1)) ”

noncomputable def max_words_safety_wit_114 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (intArray.full input_dp (201 * 41) ((@replace_Znth Int) (((live_i * 41) + live_p)) ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))) (dp_values)))
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))))
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_115 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q > (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_dp (201 * 41) ((@replace_Znth Int) (((live_i * 41) + live_p)) (live_best) (dp_values)))
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_i + 1)) ”

noncomputable def max_words_safety_wit_116 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q > (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_dp (201 * 41) ((@replace_Znth Int) (((live_i * 41) + live_p)) (live_best) (dp_values)))
  ** ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_117 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_i > input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((live_p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (live_p + 1)) ”

noncomputable def max_words_safety_wit_118 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_i > input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "i" ) )) # Int |-> (live_i))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_words_safety_wit_119 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p > input_k)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= (input_k + 1))) (PreH17 : (DPTableDone text_l words_l lengths_l dp_values live_p input_n)) (PreH18 : ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p))) (PreH19 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (((input_n * 41) + input_k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((input_n * 41) + input_k)) ”

noncomputable def max_words_safety_wit_120 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p > input_k)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= (input_k + 1))) (PreH17 : (DPTableDone text_l words_l lengths_l dp_values live_p input_n)) (PreH18 : ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p))) (PreH19 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ ((input_n * 41) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (input_n * 41)) ”

noncomputable def max_words_safety_wit_121 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p > input_k)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= (input_k + 1))) (PreH17 : (DPTableDone text_l words_l lengths_l dp_values live_p input_n)) (PreH18 : ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p))) (PreH19 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** ((( &( "p" ) )) # Int |-> (live_p))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
  ** ((( &( "r" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int |->_)
|--
  “ (41 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 41) ”

noncomputable def max_words_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (initial_ending_cells : (List (Option Int))) (initial_cnt_cells : (List (Option Int))) (initial_dp_cells : (List (Option Int))) (n : Int) (k : Int) (s : Int) (text : Int) (words : Int) (lengths : Int) (ending : Int) (cnt : Int) (dp : Int) ,
forall (PreH1 : (n = input_n)) (PreH2 : (k = input_k)) (PreH3 : (s = input_s)) (PreH4 : (text = input_text)) (PreH5 : (words = input_words)) (PreH6 : (lengths = input_lengths)) (PreH7 : (ending = input_ending)) (PreH8 : (cnt = input_cnt)) (PreH9 : (dp = input_dp)) (PreH10 : (2 <= input_k)) (PreH11 : (input_k <= 40)) (PreH12 : (1 <= input_s)) (PreH13 : (input_s <= 6)) (PreH14 : (1 <= input_n)) (PreH15 : (input_n <= 200)) (PreH16 : (input_k <= input_n)) (PreH17 : (((@Zlength Int) (text_l)) = input_n)) (PreH18 : (((@Zlength Int) (lengths_l)) = input_s)) (PreH19 : (((@Zlength Int) (words_l)) = (201 * input_s))) (PreH20 : forall (character_index : Int), ((((0 : Int) <= character_index) ∧ (character_index < input_n)) -> (((0 : Int) <= ((@Znth Int) (character_index) (text_l) ((0 : Int)))) ∧ (((@Znth Int) (character_index) (text_l) ((0 : Int))) <= 25)))) (PreH21 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> (((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)) ∧ forall (character_index : Int), (((((0 : Int) <= character_index) ∧ (character_index < ((@Znth Int) (word_index) (lengths_l) ((0 : Int))))) ∧ (character_index < 200)) -> (((0 : Int) <= ((@Znth Int) (((word_index * 201) + character_index)) (words_l) ((0 : Int)))) ∧ (((@Znth Int) (((word_index * 201) + character_index)) (words_l) ((0 : Int))) <= 25)))))) (PreH22 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) initial_ending_cells)) (PreH23 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) initial_cnt_cells)) (PreH24 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) initial_dp_cells)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "text" ) )) # Ptr |-> (text))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_ending 200 initial_ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) initial_cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) initial_dp_cells)
|--
  EX ending_cells : (List (Option Int)), EX ending_values : (List Int), EX cnt_cells : (List (Option Int)), EX dp_cells : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = (0 : Int)) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ” &&
  “ (MixedPrefixCells ending_cells ending_values (0 : Int)) ” &&
  “ (EarliestEndPrefix text_l words_l lengths_l ending_values (0 : Int)) ”
  &&  ((( &( "n" ) )) # Int |-> (input_n))
  ** ((( &( "k" ) )) # Int |-> (input_k))
  ** ((( &( "s" ) )) # Int |-> (input_s))
  ** ((( &( "text" ) )) # Ptr |-> (input_text))
  ** ((( &( "words" ) )) # Ptr |-> (input_words))
  ** ((( &( "lengths" ) )) # Ptr |-> (input_lengths))
  ** ((( &( "ending" ) )) # Ptr |-> (input_ending))
  ** ((( &( "cnt" ) )) # Ptr |-> (input_cnt))
  ** ((( &( "dp" ) )) # Ptr |-> (input_dp))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (initial_ending_cells : (List (Option Int))) (initial_cnt_cells : (List (Option Int))) (initial_dp_cells : (List (Option Int))) (n : Int) (k : Int) (s : Int) (text : Int) (words : Int) (lengths : Int) (ending : Int) (cnt : Int) (dp : Int) ,
forall (PreH1 : (n = input_n)) (PreH2 : (k = input_k)) (PreH3 : (s = input_s)) (PreH4 : (text = input_text)) (PreH5 : (words = input_words)) (PreH6 : (lengths = input_lengths)) (PreH7 : (ending = input_ending)) (PreH8 : (cnt = input_cnt)) (PreH9 : (dp = input_dp)) (PreH10 : (2 <= input_k)) (PreH11 : (input_k <= 40)) (PreH12 : (1 <= input_s)) (PreH13 : (input_s <= 6)) (PreH14 : (1 <= input_n)) (PreH15 : (input_n <= 200)) (PreH16 : (input_k <= input_n)) (PreH17 : (((@Zlength Int) (text_l)) = input_n)) (PreH18 : (((@Zlength Int) (lengths_l)) = input_s)) (PreH19 : (((@Zlength Int) (words_l)) = (201 * input_s))) (PreH20 : forall (character_index : Int), ((((0 : Int) <= character_index) ∧ (character_index < input_n)) -> (((0 : Int) <= ((@Znth Int) (character_index) (text_l) ((0 : Int)))) ∧ (((@Znth Int) (character_index) (text_l) ((0 : Int))) <= 25)))) (PreH21 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> (((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)) ∧ forall (character_index : Int), (((((0 : Int) <= character_index) ∧ (character_index < ((@Znth Int) (word_index) (lengths_l) ((0 : Int))))) ∧ (character_index < 200)) -> (((0 : Int) <= ((@Znth Int) (((word_index * 201) + character_index)) (words_l) ((0 : Int)))) ∧ (((@Znth Int) (((word_index * 201) + character_index)) (words_l) ((0 : Int))) <= 25)))))) (PreH22 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) initial_ending_cells)) (PreH23 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) initial_cnt_cells)) (PreH24 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) initial_dp_cells)) ,
  TT && emp 
|--
  EX ending_values : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (text_l))) ” &&
  “ (((@Zlength Int) (ending_values)) = (0 : Int)) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < ((@Zlength Int) (lengths_l)))) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (MixedPrefixCells initial_ending_cells ending_values (0 : Int)) ” &&
  “ (EarliestEndPrefix text_l words_l lengths_l ending_values (0 : Int)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_i < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i <= input_n)) (PreH11 : (((@Zlength Int) (ending_values)) = live_i)) (PreH12 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) (PreH15 : (MixedPrefixCells ending_cells ending_values live_i)) (PreH16 : (EarliestEndPrefix text_l words_l lengths_l ending_values live_i)) ,
  (intArray.mixed_full input_ending 200 ((@replace_Znth (Option Int)) (live_i) (((@Option.some Int) (input_n))) (ending_cells)))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX current_value : Int, EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= input_s) ” &&
  “ (((@Zlength Int) (ending_values_2)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (MixedPrefixCells ending_cells_2 (ending_values_2 ++ (current_value :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells_2) ((@Option.none Int))) = ((@Option.some Int) (current_value))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values_2 ++ (current_value :: (@List.nil Int))) live_i (0 : Int) current_value) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells_2)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (__default : (Option Int)),
forall (PreH1 : (live_i < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i <= input_n)) (PreH11 : (((@Zlength Int) (ending_values)) = live_i)) (PreH12 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) (PreH15 : (MixedPrefixCells ending_cells ending_values live_i)) (PreH16 : (EarliestEndPrefix text_l words_l lengths_l ending_values live_i)) ,
  TT && emp 
|--
  EX v1 : Int,
  “ ((Znth ((@Zlength Int) (ending_values)) ((@replace_Znth (Option Int)) (((@Zlength Int) (ending_values))) (((@Option.some Int) (input_n))) (ending_cells)) __default) = ((@Option.some Int) (v1))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= input_s) ” &&
  “ (MixedPrefixCells ((@replace_Znth (Option Int)) (((@Zlength Int) (ending_values))) (((@Option.some Int) (input_n))) (ending_cells)) (ending_values ++ (v1 :: (@List.nil Int))) (((@Zlength Int) (ending_values)) + 1)) ” &&
  “ (((@Znth (Option Int)) (((@Zlength Int) (ending_values))) (((@replace_Znth (Option Int)) (((@Zlength Int) (ending_values))) (((@Option.some Int) (input_n))) (ending_cells))) ((@Option.none Int))) = ((@Option.some Int) (v1))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values ++ (v1 :: (@List.nil Int))) ((@Zlength Int) (ending_values)) (0 : Int) v1) ”
  &&  emp
)

noncomputable def max_words_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth live_w lengths_l (0 : Int)) <= (input_n - live_i))) (PreH2 : ((Znth live_w lengths_l (0 : Int)) ≠ 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH18 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH21 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX current_value_2 : Int, EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= live_w) ” &&
  “ (live_w < input_s) ” &&
  “ (((@Zlength Int) (ending_values_2)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ ((Znth live_w lengths_l (0 : Int)) = ((@Znth Int) (live_w) (lengths_l) ((0 : Int)))) ” &&
  “ (1 <= (Znth live_w lengths_l (0 : Int))) ” &&
  “ ((Znth live_w lengths_l (0 : Int)) <= (input_n - live_i)) ” &&
  “ (1 = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (Znth live_w lengths_l (0 : Int))) ” &&
  “ (((0 : Int) < (Znth live_w lengths_l (0 : Int))) -> (((live_i + (0 : Int)) < input_n) ∧ (((live_w * 201) + (0 : Int)) < (201 * input_s)))) ” &&
  “ (MixedPrefixCells ending_cells_2 (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells_2) ((@Option.none Int))) = ((@Option.some Int) (current_value_2))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) live_i live_w current_value_2) ” &&
  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w (0 : Int)) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value_2))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells_2)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth live_w lengths_l (0 : Int)) <= (input_n - live_i))) (PreH2 : ((Znth live_w lengths_l (0 : Int)) ≠ 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH18 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH21 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  TT && emp 
|--
  EX v1 : Int,
  “ ((Znth ((@Zlength Int) (ending_values)) ending_cells __default) = ((@Option.some Int) (v1))) ” &&
  “ ((Znth live_w lengths_l (0 : Int)) = ((@Znth Int) (live_w) (lengths_l) ((0 : Int)))) ” &&
  “ (1 <= (Znth live_w lengths_l (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (Znth live_w lengths_l (0 : Int))) ” &&
  “ (((0 : Int) < (Znth live_w lengths_l (0 : Int))) -> (((((@Zlength Int) (ending_values)) + (0 : Int)) < input_n) ∧ (((live_w * 201) + (0 : Int)) < (201 * input_s)))) ” &&
  “ (MixedPrefixCells ending_cells (ending_values ++ (v1 :: (@List.nil Int))) (((@Zlength Int) (ending_values)) + 1)) ” &&
  “ (((@Znth (Option Int)) (((@Zlength Int) (ending_values))) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (v1))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values ++ (v1 :: (@List.nil Int))) ((@Zlength Int) (ending_values)) live_w v1) ” &&
  “ (PrefixMatchChecked text_l words_l lengths_l ((@Zlength Int) (ending_values)) live_w (0 : Int)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j < live_len)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i))) (PreH18 : (live_ok = 1)) (PreH19 : ((0 : Int) <= live_j)) (PreH20 : (live_j <= live_len)) (PreH21 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH22 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH23 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH24 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH25 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH26 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH27 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX current_value_2 : Int, EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= live_w) ” &&
  “ (live_w < input_s) ” &&
  “ (((@Zlength Int) (ending_values_2)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int)))) ” &&
  “ (1 <= live_len) ” &&
  “ (live_len <= (input_n - live_i)) ” &&
  “ (live_ok = 1) ” &&
  “ ((0 : Int) <= live_j) ” &&
  “ (live_j < live_len) ” &&
  “ ((0 : Int) <= (live_i + live_j)) ” &&
  “ ((live_i + live_j) < input_n) ” &&
  “ ((0 : Int) <= ((live_w * 201) + live_j)) ” &&
  “ (((live_w * 201) + live_j) < (201 * input_s)) ” &&
  “ (MixedPrefixCells ending_cells_2 (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells_2) ((@Option.none Int))) = ((@Option.some Int) (current_value_2))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) live_i live_w current_value_2) ” &&
  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value_2))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells_2)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)

noncomputable def max_words_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_i + live_j) text_l (0 : Int)) = (Znth ((live_w * 201) + live_j) words_l (0 : Int)))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i))) (PreH18 : (live_ok = 1)) (PreH19 : ((0 : Int) <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : ((0 : Int) <= (live_i + live_j))) (PreH22 : ((live_i + live_j) < input_n)) (PreH23 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH24 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH25 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH26 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH30 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX current_value_2 : Int, EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= live_w) ” &&
  “ (live_w < input_s) ” &&
  “ (((@Zlength Int) (ending_values_2)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int)))) ” &&
  “ (1 <= live_len) ” &&
  “ (live_len <= (input_n - live_i)) ” &&
  “ (live_ok = 1) ” &&
  “ ((0 : Int) <= (live_j + 1)) ” &&
  “ ((live_j + 1) <= live_len) ” &&
  “ (((live_j + 1) < live_len) -> (((live_i + (live_j + 1)) < input_n) ∧ (((live_w * 201) + (live_j + 1)) < (201 * input_s)))) ” &&
  “ (MixedPrefixCells ending_cells_2 (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells_2) ((@Option.none Int))) = ((@Option.some Int) (current_value_2))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) live_i live_w current_value_2) ” &&
  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w (live_j + 1)) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value_2))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells_2)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth (live_i + live_j) text_l (0 : Int)) = (Znth ((live_w * 201) + live_j) words_l (0 : Int)))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i))) (PreH18 : (live_ok = 1)) (PreH19 : ((0 : Int) <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : ((0 : Int) <= (live_i + live_j))) (PreH22 : ((live_i + live_j) < input_n)) (PreH23 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH24 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH25 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH26 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH30 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  TT && emp 
|--
  EX v1 : Int,
  “ ((Znth ((@Zlength Int) (ending_values)) ending_cells __default) = ((@Option.some Int) (v1))) ” &&
  “ ((0 : Int) <= (live_j + 1)) ” &&
  “ ((live_j + 1) <= ((@Znth Int) (live_w) (lengths_l) ((0 : Int)))) ” &&
  “ (((live_j + 1) < ((@Znth Int) (live_w) (lengths_l) ((0 : Int)))) -> (((((@Zlength Int) (ending_values)) + (live_j + 1)) < input_n) ∧ (((live_w * 201) + (live_j + 1)) < (201 * input_s)))) ” &&
  “ (MixedPrefixCells ending_cells (ending_values ++ (v1 :: (@List.nil Int))) (((@Zlength Int) (ending_values)) + 1)) ” &&
  “ (((@Znth (Option Int)) (((@Zlength Int) (ending_values))) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (v1))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values ++ (v1 :: (@List.nil Int))) ((@Zlength Int) (ending_values)) live_w v1) ” &&
  “ (PrefixMatchChecked text_l words_l lengths_l ((@Zlength Int) (ending_values)) live_w (live_j + 1)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_i + live_j) text_l (0 : Int)) ≠ (Znth ((live_w * 201) + live_j) words_l (0 : Int)))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i))) (PreH18 : (live_ok = 1)) (PreH19 : ((0 : Int) <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : ((0 : Int) <= (live_i + live_j))) (PreH22 : ((live_i + live_j) < input_n)) (PreH23 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH24 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH25 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH26 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH30 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  “ ((Znth (live_i + live_j) text_l (0 : Int)) ≠ (Znth ((live_w * 201) + live_j) words_l (0 : Int))) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= live_w) ” &&
  “ (live_w < input_s) ” &&
  “ (((@Zlength Int) (ending_values)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int)))) ” &&
  “ (1 <= live_len) ” &&
  “ (live_len <= (input_n - live_i)) ” &&
  “ (live_ok = 1) ” &&
  “ ((0 : Int) <= live_j) ” &&
  “ (live_j < live_len) ” &&
  “ ((0 : Int) <= (live_i + live_j)) ” &&
  “ ((live_i + live_j) < input_n) ” &&
  “ ((0 : Int) <= ((live_w * 201) + live_j)) ” &&
  “ (((live_w * 201) + live_j) < (201 * input_s)) ” &&
  “ (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value) ” &&
  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ”
  &&  (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)

noncomputable def max_words_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_ok = (0 : Int))) (PreH2 : (live_j >= live_len)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : ((0 : Int) <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : ((0 : Int) <= live_w)) (PreH13 : (live_w < input_s)) (PreH14 : (((@Zlength Int) (ending_values)) = live_i)) (PreH15 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH16 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH17 : (1 <= live_len)) (PreH18 : (live_len <= (input_n - live_i))) (PreH19 : (live_ok = 1)) (PreH20 : ((0 : Int) <= live_j)) (PreH21 : (live_j <= live_len)) (PreH22 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH23 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH24 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH25 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH26 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH27 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  (EX live_ok_2 : Int, EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX current_value_2 : Int, EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ ((Znth (live_i + live_j) text_l (0 : Int)) ≠ (Znth ((live_w * 201) + live_j) words_l (0 : Int))) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= live_w) ” &&
  “ (live_w < input_s) ” &&
  “ (((@Zlength Int) (ending_values_2)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int)))) ” &&
  “ (1 <= live_len) ” &&
  “ (live_len <= (input_n - live_i)) ” &&
  “ (live_ok_2 = 1) ” &&
  “ ((0 : Int) <= live_j) ” &&
  “ (live_j < live_len) ” &&
  “ ((0 : Int) <= (live_i + live_j)) ” &&
  “ ((live_i + live_j) < input_n) ” &&
  “ ((0 : Int) <= ((live_w * 201) + live_j)) ” &&
  “ (((live_w * 201) + live_j) < (201 * input_s)) ” &&
  “ (MixedPrefixCells ending_cells_2 (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells_2) ((@Option.none Int))) = ((@Option.some Int) (current_value_2))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) live_i live_w current_value_2) ” &&
  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_ending 200 ending_cells_2)
  ** (intArray.full input_text input_n text_l)
  ** ((( &( "ok" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2))
  ||
  (“ (((live_i + live_len) - 1) >= current_value) ” &&
  “ (live_ok ≠ (0 : Int)) ” &&
  “ (live_j >= live_len) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= live_w) ” &&
  “ (live_w < input_s) ” &&
  “ (((@Zlength Int) (ending_values)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int)))) ” &&
  “ (1 <= live_len) ” &&
  “ (live_len <= (input_n - live_i)) ” &&
  “ (live_ok = 1) ” &&
  “ ((0 : Int) <= live_j) ” &&
  “ (live_j <= live_len) ” &&
  “ ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s)))) ” &&
  “ (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value) ” &&
  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ”
  &&  ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells))

noncomputable def max_words_entail_wit_6_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) >= current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  “ (((live_i + live_len) - 1) >= current_value) ” &&
  “ (live_ok ≠ (0 : Int)) ” &&
  “ (live_j >= live_len) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= live_w) ” &&
  “ (live_w < input_s) ” &&
  “ (((@Zlength Int) (ending_values)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int)))) ” &&
  “ (1 <= live_len) ” &&
  “ (live_len <= (input_n - live_i)) ” &&
  “ (live_ok = 1) ” &&
  “ ((0 : Int) <= live_j) ” &&
  “ (live_j <= live_len) ” &&
  “ ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s)))) ” &&
  “ (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value) ” &&
  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)

noncomputable def max_words_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) < current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (((live_i + live_len) - 1)))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX current_value_2 : Int, EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= (live_w + 1)) ” &&
  “ ((live_w + 1) <= input_s) ” &&
  “ (((@Zlength Int) (ending_values_2)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (MixedPrefixCells ending_cells_2 (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells_2) ((@Option.none Int))) = ((@Option.some Int) (current_value_2))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) live_i (live_w + 1) current_value_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value_2))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells_2)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) < current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  TT && emp 
|--
  “ (EarliestEndScan text_l words_l lengths_l (ending_values ++ (((live_i + live_len) - 1) :: (@List.nil Int))) live_i (live_w + 1) ((live_i + live_len) - 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (((live_i + live_len) - 1)))) ” &&
  “ (MixedPrefixCells ending_cells (ending_values ++ (((live_i + live_len) - 1) :: (@List.nil Int))) (live_i + 1)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) < current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (EarliestEndScan text_l words_l lengths_l (ending_values ++ (((live_i + live_len) - 1) :: (@List.nil Int))) live_i (live_w + 1) ((live_i + live_len) - 1))

noncomputable def max_words_entail_wit_7_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) < current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (((live_i + live_len) - 1))))

noncomputable def max_words_entail_wit_7_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) < current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (MixedPrefixCells ending_cells (ending_values ++ (((live_i + live_len) - 1) :: (@List.nil Int))) (live_i + 1))

noncomputable def max_words_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_i + live_j) text_l (0 : Int)) ≠ (Znth ((live_w * 201) + live_j) words_l (0 : Int)))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i))) (PreH18 : (live_ok = 1)) (PreH19 : ((0 : Int) <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : ((0 : Int) <= (live_i + live_j))) (PreH22 : ((live_i + live_j) < input_n)) (PreH23 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH24 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH25 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH26 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH30 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX current_value_2 : Int, EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= (live_w + 1)) ” &&
  “ ((live_w + 1) <= input_s) ” &&
  “ (((@Zlength Int) (ending_values_2)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (MixedPrefixCells ending_cells_2 (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells_2) ((@Option.none Int))) = ((@Option.some Int) (current_value_2))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) live_i (live_w + 1) current_value_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value_2))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells_2)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth (live_i + live_j) text_l (0 : Int)) ≠ (Znth ((live_w * 201) + live_j) words_l (0 : Int)))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i))) (PreH18 : (live_ok = 1)) (PreH19 : ((0 : Int) <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : ((0 : Int) <= (live_i + live_j))) (PreH22 : ((live_i + live_j) < input_n)) (PreH23 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH24 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH25 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH26 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH30 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  TT && emp 
|--
  EX v1 : Int,
  “ ((Znth ((@Zlength Int) (ending_values)) ending_cells __default) = ((@Option.some Int) (v1))) ” &&
  “ ((0 : Int) <= (live_w + 1)) ” &&
  “ ((live_w + 1) <= input_s) ” &&
  “ (MixedPrefixCells ending_cells (ending_values ++ (v1 :: (@List.nil Int))) (((@Zlength Int) (ending_values)) + 1)) ” &&
  “ (((@Znth (Option Int)) (((@Zlength Int) (ending_values))) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (v1))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values ++ (v1 :: (@List.nil Int))) ((@Zlength Int) (ending_values)) (live_w + 1) v1) ”
  &&  emp
)

noncomputable def max_words_entail_wit_7_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) >= current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "j" ) )) # Int |-> (live_j))
  ** ((( &( "len" ) )) # Int |-> (live_len))
  ** ((( &( "ok" ) )) # Int |-> (live_ok))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX current_value_2 : Int, EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= (live_w + 1)) ” &&
  “ ((live_w + 1) <= input_s) ” &&
  “ (((@Zlength Int) (ending_values_2)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (MixedPrefixCells ending_cells_2 (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells_2) ((@Option.none Int))) = ((@Option.some Int) (current_value_2))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) live_i (live_w + 1) current_value_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value_2))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells_2)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
  ** ((( &( "len" ) )) # Int |->_)
  ** ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) >= current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  TT && emp 
|--
  “ (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i (live_w + 1) current_value) ”
  &&  emp
)

noncomputable def max_words_entail_wit_7_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (((live_i + live_len) - 1) >= current_value)) (PreH2 : (live_ok ≠ (0 : Int))) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i))) (PreH20 : (live_ok = 1)) (PreH21 : ((0 : Int) <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j) < input_n) ∧ (((live_w * 201) + live_j) < (201 * input_s))))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i (live_w + 1) current_value)

noncomputable def max_words_entail_wit_7_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth live_w lengths_l (0 : Int)) = 201)) (PreH2 : (live_w < input_s)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : ((0 : Int) <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : ((0 : Int) <= live_w)) (PreH13 : (live_w <= input_s)) (PreH14 : (((@Zlength Int) (ending_values)) = live_i)) (PreH15 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH16 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH17 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH18 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |-> ((Znth live_w lengths_l (0 : Int))))
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX current_value_2 : Int, EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= (live_w + 1)) ” &&
  “ ((live_w + 1) <= input_s) ” &&
  “ (((@Zlength Int) (ending_values_2)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (MixedPrefixCells ending_cells_2 (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells_2) ((@Option.none Int))) = ((@Option.some Int) (current_value_2))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) live_i (live_w + 1) current_value_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value_2))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells_2)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
  ** ((( &( "len" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth live_w lengths_l (0 : Int)) = 201)) (PreH2 : (live_w < input_s)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : ((0 : Int) <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : ((0 : Int) <= live_w)) (PreH13 : (live_w <= input_s)) (PreH14 : (((@Zlength Int) (ending_values)) = live_i)) (PreH15 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH16 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH17 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH18 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  TT && emp 
|--
  EX v1 : Int,
  “ ((Znth ((@Zlength Int) (ending_values)) ending_cells __default) = ((@Option.some Int) (v1))) ” &&
  “ ((0 : Int) <= (live_w + 1)) ” &&
  “ ((live_w + 1) <= input_s) ” &&
  “ (MixedPrefixCells ending_cells (ending_values ++ (v1 :: (@List.nil Int))) (((@Zlength Int) (ending_values)) + 1)) ” &&
  “ (((@Znth (Option Int)) (((@Zlength Int) (ending_values))) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (v1))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values ++ (v1 :: (@List.nil Int))) ((@Zlength Int) (ending_values)) (live_w + 1) v1) ”
  &&  emp
)

noncomputable def max_words_entail_wit_7_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth live_w lengths_l (0 : Int)) > (input_n - live_i))) (PreH2 : ((Znth live_w lengths_l (0 : Int)) ≠ 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH18 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH21 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "len" ) )) # Int |-> ((Znth live_w lengths_l (0 : Int))))
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX current_value_2 : Int, EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= (live_w + 1)) ” &&
  “ ((live_w + 1) <= input_s) ” &&
  “ (((@Zlength Int) (ending_values_2)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (MixedPrefixCells ending_cells_2 (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells_2) ((@Option.none Int))) = ((@Option.some Int) (current_value_2))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values_2 ++ (current_value_2 :: (@List.nil Int))) live_i (live_w + 1) current_value_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value_2))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells_2)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
  ** ((( &( "len" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth live_w lengths_l (0 : Int)) > (input_n - live_i))) (PreH2 : ((Znth live_w lengths_l (0 : Int)) ≠ 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH18 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH21 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  TT && emp 
|--
  EX v1 : Int,
  “ ((Znth ((@Zlength Int) (ending_values)) ending_cells __default) = ((@Option.some Int) (v1))) ” &&
  “ ((0 : Int) <= (live_w + 1)) ” &&
  “ ((live_w + 1) <= input_s) ” &&
  “ (MixedPrefixCells ending_cells (ending_values ++ (v1 :: (@List.nil Int))) (((@Zlength Int) (ending_values)) + 1)) ” &&
  “ (((@Znth (Option Int)) (((@Zlength Int) (ending_values))) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (v1))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values ++ (v1 :: (@List.nil Int))) ((@Zlength Int) (ending_values)) (live_w + 1) v1) ”
  &&  emp
)

noncomputable def max_words_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_w >= input_s)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w <= input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH16 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH17 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH18 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "w" ) )) # Int |-> (live_w))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= (live_i + 1)) ” &&
  “ ((live_i + 1) <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = (live_i + 1)) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 (live_i + 1)) ” &&
  “ (EarliestEndPrefix text_l words_l lengths_l ending_values_2 (live_i + 1)) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_ending 200 ending_cells_2)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
  ** ((( &( "w" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_ending : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (current_value <= INT_MAX)) (PreH2 : (current_value >= INT_MIN)) (PreH3 : (live_w >= input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : ((0 : Int) <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : ((0 : Int) <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Int) (ending_values)) = live_i)) (PreH16 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH18 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH21 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= (live_i + 1)) ” &&
  “ ((live_i + 1) <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = (live_i + 1)) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 (live_i + 1)) ” &&
  “ (EarliestEndPrefix text_l words_l lengths_l ending_values_2 (live_i + 1)) ”
  &&  (intArray.mixed_full input_ending 200 ending_cells_2)
)

noncomputable def max_words_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_i >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i <= input_n)) (PreH11 : (((@Zlength Int) (ending_values)) = live_i)) (PreH12 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) (PreH15 : (MixedPrefixCells ending_cells ending_values live_i)) (PreH16 : (EarliestEndPrefix text_l words_l lengths_l ending_values live_i)) ,
  ((( &( "i" ) )) # Int |-> (live_i))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 201) ” &&
  “ (CountZeroInit cnt_cells_2 (0 : Int) (0 : Int)) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
  ** ((( &( "i" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_ending : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_i >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i <= input_n)) (PreH11 : (((@Zlength Int) (ending_values)) = live_i)) (PreH12 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) (PreH15 : (MixedPrefixCells ending_cells ending_values live_i)) (PreH16 : (EarliestEndPrefix text_l words_l lengths_l ending_values live_i)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 201) ” &&
  “ (CountZeroInit cnt_cells (0 : Int) (0 : Int)) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ”
  &&  (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
)

noncomputable def max_words_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_l < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l <= 201)) (PreH14 : (CountZeroInit cnt_cells live_l (0 : Int))) (PreH15 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ ((0 : Int) <= live_l) ” &&
  “ (live_l < 201) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 201) ” &&
  “ (CountZeroInit cnt_cells_2 live_l (0 : Int)) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)

noncomputable def max_words_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ ((0 : Int) <= (live_l + 1)) ” &&
  “ ((live_l + 1) <= 201) ” &&
  “ (CountZeroInit cnt_cells_2 (live_l + 1) (0 : Int)) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
  ** ((( &( "r" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  TT && emp 
|--
  “ (CountZeroInit cnt_cells (live_l + 1) (0 : Int)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (CountZeroInit cnt_cells (live_l + 1) (0 : Int))

noncomputable def max_words_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_cnt (201 * 201) ((@replace_Znth (Option Int)) (((live_l * 201) + live_r)) (((@Option.some Int) ((0 : Int)))) (cnt_cells)))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_cells_2 : (List (Option Int)), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ ((0 : Int) <= live_l) ” &&
  “ (live_l < 201) ” &&
  “ ((0 : Int) <= (live_r + 1)) ” &&
  “ ((live_r + 1) <= 201) ” &&
  “ (CountZeroInit cnt_cells_2 live_l (live_r + 1)) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  TT && emp 
|--
  “ (CountZeroInit ((@replace_Znth (Option Int)) (((live_l * 201) + live_r)) (((@Option.some Int) ((0 : Int)))) (cnt_cells)) live_l (live_r + 1)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (CountZeroInit ((@replace_Znth (Option Int)) (((live_l * 201) + live_r)) (((@Option.some Int) ((0 : Int)))) (cnt_cells)) live_l (live_r + 1))

noncomputable def max_words_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_l >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l <= 201)) (PreH14 : (CountZeroInit cnt_cells live_l (0 : Int))) (PreH15 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values : (List Int), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ ((-1) <= (input_n - 1)) ” &&
  “ ((input_n - 1) <= (input_n - 1)) ” &&
  “ (IntervalTableReady text_l words_l lengths_l ending_values_2 cnt_values (input_n - 1)) ” &&
  “ forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_cnt : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_l >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l <= 201)) (PreH14 : (CountZeroInit cnt_cells live_l (0 : Int))) (PreH15 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX cnt_values : (List Int),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ ((-1) <= (input_n - 1)) ” &&
  “ ((input_n - 1) <= (input_n - 1)) ” &&
  “ (IntervalTableReady text_l words_l lengths_l ending_values cnt_values (input_n - 1)) ” &&
  “ forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ”
  &&  (intArray.full input_cnt (201 * 201) cnt_values)
)

noncomputable def max_words_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_l >= (0 : Int))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l)) (PreH16 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ ((0 : Int) <= live_l) ” &&
  “ (live_l < input_n) ” &&
  “ (live_l <= live_l) ” &&
  “ (live_l <= input_n) ” &&
  “ (IntervalRowProgress text_l words_l lengths_l ending_values_2 cnt_values_2 live_l live_l) ” &&
  “ forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values_2) ((0 : Int))) = (0 : Int))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_l >= (0 : Int))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l)) (PreH16 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  TT && emp 
|--
  “ (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_l) ”
  &&  emp
)

noncomputable def max_words_entail_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_l >= (0 : Int))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l)) (PreH16 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_l)

noncomputable def max_words_entail_wit_15_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_cnt (201 * 201) ((@replace_Znth Int) (((live_l * 201) + live_r)) (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)) (cnt_values)))
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "v" ) )) # Int |-> (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)))
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ ((0 : Int) <= live_l) ” &&
  “ (live_l < input_n) ” &&
  “ (live_l <= (live_r + 1)) ” &&
  “ ((live_r + 1) <= input_n) ” &&
  “ (IntervalRowProgress text_l words_l lengths_l ending_values_2 cnt_values_2 live_l (live_r + 1)) ” &&
  “ forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values_2) ((0 : Int))) = (0 : Int))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
  ** ((( &( "v" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  TT && emp 
|--
  “ forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= ((@Zlength Int) (ending_values)))) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (((@replace_Znth Int) (((live_l * 201) + live_r)) (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)) (cnt_values))) ((0 : Int))) = (0 : Int))) ” &&
  “ (IntervalRowProgress text_l words_l lengths_l ending_values ((@replace_Znth Int) (((live_l * 201) + live_r)) (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)) (cnt_values)) live_l (live_r + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((live_l * 201) + live_r)) (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)) (cnt_values)))) = (201 * 201)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_15_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= ((@Zlength Int) (ending_values)))) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (((@replace_Znth Int) (((live_l * 201) + live_r)) (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)) (cnt_values))) ((0 : Int))) = (0 : Int)))

noncomputable def max_words_entail_wit_15_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (IntervalRowProgress text_l words_l lengths_l ending_values ((@replace_Znth Int) (((live_l * 201) + live_r)) (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)) (cnt_values)) live_l (live_r + 1))

noncomputable def max_words_entail_wit_15_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((live_l * 201) + live_r)) (((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int)) + 1)) (cnt_values)))) = (201 * 201))

noncomputable def max_words_entail_wit_15_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_cnt (201 * 201) ((@replace_Znth Int) (((live_l * 201) + live_r)) ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))) (cnt_values)))
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
  ** ((( &( "v" ) )) # Int |-> ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))))
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ ((0 : Int) <= live_l) ” &&
  “ (live_l < input_n) ” &&
  “ (live_l <= (live_r + 1)) ” &&
  “ ((live_r + 1) <= input_n) ” &&
  “ (IntervalRowProgress text_l words_l lengths_l ending_values_2 cnt_values_2 live_l (live_r + 1)) ” &&
  “ forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values_2) ((0 : Int))) = (0 : Int))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
  ** ((( &( "v" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  TT && emp 
|--
  “ forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= ((@Zlength Int) (ending_values)))) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (((@replace_Znth Int) (((live_l * 201) + live_r)) ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))) (cnt_values))) ((0 : Int))) = (0 : Int))) ” &&
  “ (IntervalRowProgress text_l words_l lengths_l ending_values ((@replace_Znth Int) (((live_l * 201) + live_r)) ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))) (cnt_values)) live_l (live_r + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((live_l * 201) + live_r)) ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))) (cnt_values)))) = (201 * 201)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_15_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= ((@Zlength Int) (ending_values)))) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (((@replace_Znth Int) (((live_l * 201) + live_r)) ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))) (cnt_values))) ((0 : Int))) = (0 : Int)))

noncomputable def max_words_entail_wit_15_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (IntervalRowProgress text_l words_l lengths_l ending_values ((@replace_Znth Int) (((live_l * 201) + live_r)) ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))) (cnt_values)) live_l (live_r + 1))

noncomputable def max_words_entail_wit_15_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((live_l * 201) + live_r)) ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))) (cnt_values)))) = (201 * 201))

noncomputable def max_words_entail_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((0 : Int) <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH18 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "r" ) )) # Int |-> (live_r))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ ((-1) <= (live_l - 1)) ” &&
  “ ((live_l - 1) <= (input_n - 1)) ” &&
  “ (IntervalTableReady text_l words_l lengths_l ending_values_2 cnt_values_2 (live_l - 1)) ” &&
  “ forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values_2) ((0 : Int))) = (0 : Int))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells_2) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
  ** ((( &( "r" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((0 : Int) <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH18 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  TT && emp 
|--
  “ (IntervalTableReady text_l words_l lengths_l ending_values cnt_values (live_l - 1)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((0 : Int) <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH18 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (IntervalTableReady text_l words_l lengths_l ending_values cnt_values (live_l - 1))

noncomputable def max_words_entail_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_l < (0 : Int))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l)) (PreH16 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  ((( &( "l" ) )) # Int |-> (live_l))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 201) ” &&
  “ (DPZeroInit dp_cells_2 (0 : Int) (0 : Int)) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
  ** ((( &( "l" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_l < (0 : Int))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l)) (PreH16 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  TT && emp 
|--
  “ (DPZeroInit dp_cells (0 : Int) (0 : Int)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_17_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_l < (0 : Int))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l)) (PreH16 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (DPZeroInit dp_cells (0 : Int) (0 : Int))

noncomputable def max_words_entail_wit_17_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_l < (0 : Int))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l)) (PreH16 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))

noncomputable def max_words_entail_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_i < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i <= 201)) (PreH16 : (DPZeroInit dp_cells live_i (0 : Int))) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1)) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < 201) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 41) ” &&
  “ (DPZeroInit dp_cells_2 live_i (0 : Int)) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)

noncomputable def max_words_entail_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j >= 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  ((( &( "j" ) )) # Int |-> (live_j))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1)) ” &&
  “ ((0 : Int) <= (live_i + 1)) ” &&
  “ ((live_i + 1) <= 201) ” &&
  “ (DPZeroInit dp_cells_2 (live_i + 1) (0 : Int)) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
  ** ((( &( "j" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j >= 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  TT && emp 
|--
  “ (DPZeroInit dp_cells (live_i + 1) (0 : Int)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j >= 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  (DPZeroInit dp_cells (live_i + 1) (0 : Int))

noncomputable def max_words_entail_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  (intArray.mixed_full input_dp (201 * 41) ((@replace_Znth (Option Int)) (((live_i * 41) + live_j)) (((@Option.some Int) ((0 : Int)))) (dp_cells)))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_cells_2 : (List (Option Int)),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1)) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < 201) ” &&
  “ ((0 : Int) <= (live_j + 1)) ” &&
  “ ((live_j + 1) <= 41) ” &&
  “ (DPZeroInit dp_cells_2 live_i (live_j + 1)) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells_2)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  TT && emp 
|--
  “ (DPZeroInit ((@replace_Znth (Option Int)) (((live_i * 41) + live_j)) (((@Option.some Int) ((0 : Int)))) (dp_cells)) live_i (live_j + 1)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  (DPZeroInit ((@replace_Znth (Option Int)) (((live_i * 41) + live_j)) (((@Option.some Int) ((0 : Int)))) (dp_cells)) live_i (live_j + 1))

noncomputable def max_words_entail_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_i >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i <= 201)) (PreH16 : (DPZeroInit dp_cells live_i (0 : Int))) ,
  ((( &( "i" ) )) # Int |-> (live_i))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_values : (List Int),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1)) ” &&
  “ (((@Zlength Int) (dp_values)) = (201 * 41)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (input_k + 1)) ” &&
  “ (DPTableDone text_l words_l lengths_l dp_values 1 input_n) ” &&
  “ ((1 <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values 1 1)) ” &&
  “ (DPTableFutureZero dp_values input_n input_k 1) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** ((( &( "i" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_i >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i <= 201)) (PreH16 : (DPZeroInit dp_cells live_i (0 : Int))) ,
  (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  EX ending_cells_2 : (List (Option Int)), EX dp_values : (List Int),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1)) ” &&
  “ (((@Zlength Int) (dp_values)) = (201 * 41)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (input_k + 1)) ” &&
  “ (DPTableDone text_l words_l lengths_l dp_values 1 input_n) ” &&
  “ ((1 <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values 1 1)) ” &&
  “ (DPTableFutureZero dp_values input_n input_k 1) ”
  &&  (intArray.full input_dp (201 * 41) dp_values)
)

noncomputable def max_words_entail_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p <= input_k)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= (input_k + 1))) (PreH17 : (DPTableDone text_l words_l lengths_l dp_values live_p input_n)) (PreH18 : ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p))) (PreH19 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_values_2 : (List Int),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = (201 * 41)) ” &&
  “ (1 <= live_p) ” &&
  “ (live_p <= input_k) ” &&
  “ (live_p <= live_p) ” &&
  “ (live_p <= (input_n + 1)) ” &&
  “ (DPTablePrefix text_l words_l lengths_l dp_values_2 live_p live_p) ” &&
  “ (DPTableFutureZero dp_values_2 input_n input_k live_p) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.full input_dp (201 * 41) dp_values_2)

noncomputable def max_words_entail_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p ≠ 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_values_2 : (List Int),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = (201 * 41)) ” &&
  “ (2 <= live_p) ” &&
  “ (live_p <= input_k) ” &&
  “ (live_p <= live_i) ” &&
  “ (live_i <= input_n) ” &&
  “ ((live_p - 1) <= (live_p - 1)) ” &&
  “ ((live_p - 1) <= live_i) ” &&
  “ (DPTablePrefix text_l words_l lengths_l dp_values_2 live_p live_i) ” &&
  “ (DPTableFutureZero dp_values_2 input_n input_k live_p) ” &&
  “ (DPBestPrefix text_l words_l lengths_l ending_values_2 live_i live_p (live_p - 1) dp_values_2 (0 : Int)) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.full input_dp (201 * 41) dp_values_2)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p ≠ 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  TT && emp 
|--
  “ (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p (live_p - 1) dp_values (0 : Int)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_23_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p ≠ 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p (live_p - 1) dp_values (0 : Int))

noncomputable def max_words_entail_wit_24_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))) > live_best)) (PreH2 : (live_q <= (live_i - 1))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** ((( &( "v" ) )) # Int |-> (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int)))))
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_values_2 : (List Int),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = (201 * 41)) ” &&
  “ (2 <= live_p) ” &&
  “ (live_p <= input_k) ” &&
  “ (live_p <= live_i) ” &&
  “ (live_i <= input_n) ” &&
  “ ((live_p - 1) <= (live_q + 1)) ” &&
  “ ((live_q + 1) <= live_i) ” &&
  “ (DPTablePrefix text_l words_l lengths_l dp_values_2 live_p live_i) ” &&
  “ (DPTableFutureZero dp_values_2 input_n input_k live_p) ” &&
  “ (DPBestPrefix text_l words_l lengths_l ending_values_2 live_i live_p (live_q + 1) dp_values_2 ((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int)))) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.full input_dp (201 * 41) dp_values_2)
  ** ((( &( "v" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))) > live_best)) (PreH2 : (live_q <= (live_i - 1))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  TT && emp 
|--
  “ (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p (live_q + 1) dp_values ((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int)))) ”
  &&  emp
)

noncomputable def max_words_entail_wit_24_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))) > live_best)) (PreH2 : (live_q <= (live_i - 1))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p (live_q + 1) dp_values ((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))))

noncomputable def max_words_entail_wit_24_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))) <= live_best)) (PreH2 : (live_q <= (live_i - 1))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** ((( &( "v" ) )) # Int |-> (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int)))))
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_values_2 : (List Int),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = (201 * 41)) ” &&
  “ (2 <= live_p) ” &&
  “ (live_p <= input_k) ” &&
  “ (live_p <= live_i) ” &&
  “ (live_i <= input_n) ” &&
  “ ((live_p - 1) <= (live_q + 1)) ” &&
  “ ((live_q + 1) <= live_i) ” &&
  “ (DPTablePrefix text_l words_l lengths_l dp_values_2 live_p live_i) ” &&
  “ (DPTableFutureZero dp_values_2 input_n input_k live_p) ” &&
  “ (DPBestPrefix text_l words_l lengths_l ending_values_2 live_i live_p (live_q + 1) dp_values_2 live_best) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.full input_dp (201 * 41) dp_values_2)
  ** ((( &( "v" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))) <= live_best)) (PreH2 : (live_q <= (live_i - 1))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  TT && emp 
|--
  “ (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p (live_q + 1) dp_values live_best) ”
  &&  emp
)

noncomputable def max_words_entail_wit_24_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int)) + (Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))) <= live_best)) (PreH2 : (live_q <= (live_i - 1))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p (live_q + 1) dp_values live_best)

noncomputable def max_words_entail_wit_25_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (intArray.full input_dp (201 * 41) ((@replace_Znth Int) (((live_i * 41) + live_p)) ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))) (dp_values)))
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** ((( &( "best" ) )) # Int |-> ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))))
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_values_2 : (List Int),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = (201 * 41)) ” &&
  “ (1 <= live_p) ” &&
  “ (live_p <= input_k) ” &&
  “ (live_p <= (live_i + 1)) ” &&
  “ ((live_i + 1) <= (input_n + 1)) ” &&
  “ (DPTablePrefix text_l words_l lengths_l dp_values_2 live_p (live_i + 1)) ” &&
  “ (DPTableFutureZero dp_values_2 input_n input_k live_p) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.full input_dp (201 * 41) dp_values_2)
  ** ((( &( "best" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  TT && emp 
|--
  “ (DPTableFutureZero ((@replace_Znth Int) (((live_i * 41) + 1)) ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))) (dp_values)) input_n input_k 1) ” &&
  “ (DPTablePrefix text_l words_l lengths_l ((@replace_Znth Int) (((live_i * 41) + 1)) ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))) (dp_values)) 1 (live_i + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((live_i * 41) + 1)) ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))) (dp_values)))) = (201 * 41)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_25_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (DPTableFutureZero ((@replace_Znth Int) (((live_i * 41) + 1)) ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))) (dp_values)) input_n input_k 1)

noncomputable def max_words_entail_wit_25_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (DPTablePrefix text_l words_l lengths_l ((@replace_Znth Int) (((live_i * 41) + 1)) ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))) (dp_values)) 1 (live_i + 1))

noncomputable def max_words_entail_wit_25_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((live_i * 41) + 1)) ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))) (dp_values)))) = (201 * 41))

noncomputable def max_words_entail_wit_25_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q > (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_dp (201 * 41) ((@replace_Znth Int) (((live_i * 41) + live_p)) (live_best) (dp_values)))
  ** ((( &( "q" ) )) # Int |-> (live_q))
  ** ((( &( "best" ) )) # Int |-> (live_best))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_values_2 : (List Int),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = (201 * 41)) ” &&
  “ (1 <= live_p) ” &&
  “ (live_p <= input_k) ” &&
  “ (live_p <= (live_i + 1)) ” &&
  “ ((live_i + 1) <= (input_n + 1)) ” &&
  “ (DPTablePrefix text_l words_l lengths_l dp_values_2 live_p (live_i + 1)) ” &&
  “ (DPTableFutureZero dp_values_2 input_n input_k live_p) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.full input_dp (201 * 41) dp_values_2)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "q" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q > (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  TT && emp 
|--
  “ (DPTableFutureZero ((@replace_Znth Int) (((live_i * 41) + live_p)) (live_best) (dp_values)) input_n input_k live_p) ” &&
  “ (DPTablePrefix text_l words_l lengths_l ((@replace_Znth Int) (((live_i * 41) + live_p)) (live_best) (dp_values)) live_p (live_i + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((live_i * 41) + live_p)) (live_best) (dp_values)))) = (201 * 41)) ”
  &&  emp
)

noncomputable def max_words_entail_wit_25_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q > (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (DPTableFutureZero ((@replace_Znth Int) (((live_i * 41) + live_p)) (live_best) (dp_values)) input_n input_k live_p)

noncomputable def max_words_entail_wit_25_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q > (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (DPTablePrefix text_l words_l lengths_l ((@replace_Znth Int) (((live_i * 41) + live_p)) (live_best) (dp_values)) live_p (live_i + 1))

noncomputable def max_words_entail_wit_25_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q > (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((live_i * 41) + live_p)) (live_best) (dp_values)))) = (201 * 41))

noncomputable def max_words_entail_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_i > input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  ((( &( "i" ) )) # Int |-> (live_i))
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_values_2 : (List Int), EX dp_values_2 : (List Int),
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = (201 * 41)) ” &&
  “ (1 <= (live_p + 1)) ” &&
  “ ((live_p + 1) <= (input_k + 1)) ” &&
  “ (DPTableDone text_l words_l lengths_l dp_values_2 (live_p + 1) input_n) ” &&
  “ (((live_p + 1) <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values_2 (live_p + 1) (live_p + 1))) ” &&
  “ (DPTableFutureZero dp_values_2 input_n input_k (live_p + 1)) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values_2)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values_2)
  ** (intArray.full input_dp (201 * 41) dp_values_2)
  ** ((( &( "i" ) )) # Int |->_)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_i > input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  TT && emp 
|--
  “ (DPTableFutureZero dp_values input_n input_k (live_p + 1)) ” &&
  “ (((live_p + 1) <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values (live_p + 1) (live_p + 1))) ” &&
  “ (DPTableDone text_l words_l lengths_l dp_values (live_p + 1) input_n) ”
  &&  emp
)

noncomputable def max_words_entail_wit_26_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_i > input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (DPTableFutureZero dp_values input_n input_k (live_p + 1))

noncomputable def max_words_entail_wit_26_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_i > input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (((live_p + 1) <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values (live_p + 1) (live_p + 1)))

noncomputable def max_words_entail_wit_26_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_i > input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (DPTableDone text_l words_l lengths_l dp_values (live_p + 1) input_n)

noncomputable def max_words_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p > input_k)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= (input_k + 1))) (PreH17 : (DPTableDone text_l words_l lengths_l dp_values live_p input_n)) (PreH18 : ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p))) (PreH19 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (intArray.full input_dp (201 * 41) dp_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_cells : (List (Option Int)), EX cnt_values_2 : (List Int), EX dp_cells : (List (Option Int)), EX dp_values_2 : (List Int),
  “ (MaximumWordCount input_n input_k input_s text_l words_l lengths_l (Znth ((input_n * 41) + input_k) dp_values (0 : Int))) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ (TableCells cnt_cells cnt_values_2) ” &&
  “ (((@Zlength Int) (dp_values_2)) = (201 * 41)) ” &&
  “ (DPCells dp_cells dp_values_2 (input_n + 1) (input_k + 1)) ”
  &&  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_ending 200 ending_cells_2)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
) ∨
(
forall (input_n : Int) (input_k : Int) (input_s : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p > input_k)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= (input_k + 1))) (PreH17 : (DPTableDone text_l words_l lengths_l dp_values live_p input_n)) (PreH18 : ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p))) (PreH19 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (intArray.full input_dp (201 * 41) dp_values)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
|--
  EX ending_cells_2 : (List (Option Int)), EX ending_values_2 : (List Int), EX cnt_cells : (List (Option Int)), EX cnt_values_2 : (List Int), EX dp_cells : (List (Option Int)), EX dp_values_2 : (List Int),
  “ (MaximumWordCount input_n input_k input_s text_l words_l lengths_l (Znth ((input_n * 41) + input_k) dp_values (0 : Int))) ” &&
  “ (((@Zlength Int) (ending_values_2)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values_2) ” &&
  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n) ” &&
  “ (((@Zlength Int) (cnt_values_2)) = (201 * 201)) ” &&
  “ (TableCells cnt_cells cnt_values_2) ” &&
  “ (((@Zlength Int) (dp_values_2)) = (201 * 41)) ” &&
  “ (DPCells dp_cells dp_values_2 (input_n + 1) (input_k + 1)) ”
  &&  (intArray.mixed_full input_ending 200 ending_cells_2)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
)

noncomputable def max_words_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_i < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i <= input_n)) (PreH11 : (((@Zlength Int) (ending_values)) = live_i)) (PreH12 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) (PreH15 : (MixedPrefixCells ending_cells ending_values live_i)) (PreH16 : (EarliestEndPrefix text_l words_l lengths_l ending_values live_i)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  “ (live_i < input_n) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ” &&
  “ (MixedPrefixCells ending_cells ending_values live_i) ” &&
  “ (EarliestEndPrefix text_l words_l lengths_l ending_values live_i) ”
  &&  (((input_ending + (live_i * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)

noncomputable def max_words_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_w < input_s)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : ((0 : Int) <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : ((0 : Int) <= live_w)) (PreH12 : (live_w <= input_s)) (PreH13 : (((@Zlength Int) (ending_values)) = live_i)) (PreH14 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH15 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH16 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH17 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH18 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  “ (live_w < input_s) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= live_w) ” &&
  “ (live_w <= input_s) ” &&
  “ (((@Zlength Int) (ending_values)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ”
  &&  (((input_lengths + (live_w * sizeof(INT)))) # Int |-> ((Znth live_w lengths_l (0 : Int))))
  ** (intArray.missing_i input_lengths live_w (0 : Int) input_s lengths_l)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)

noncomputable def max_words_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : ((0 : Int) <= live_i)) (PreH9 : (live_i < input_n)) (PreH10 : ((0 : Int) <= live_w)) (PreH11 : (live_w < input_s)) (PreH12 : (((@Zlength Int) (ending_values)) = live_i)) (PreH13 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH14 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH15 : (1 <= live_len)) (PreH16 : (live_len <= (input_n - live_i))) (PreH17 : (live_ok = 1)) (PreH18 : ((0 : Int) <= live_j)) (PreH19 : (live_j < live_len)) (PreH20 : ((0 : Int) <= (live_i + live_j))) (PreH21 : ((live_i + live_j) < input_n)) (PreH22 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH23 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= live_w) ” &&
  “ (live_w < input_s) ” &&
  “ (((@Zlength Int) (ending_values)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int)))) ” &&
  “ (1 <= live_len) ” &&
  “ (live_len <= (input_n - live_i)) ” &&
  “ (live_ok = 1) ” &&
  “ ((0 : Int) <= live_j) ” &&
  “ (live_j < live_len) ” &&
  “ ((0 : Int) <= (live_i + live_j)) ” &&
  “ ((live_i + live_j) < input_n) ” &&
  “ ((0 : Int) <= ((live_w * 201) + live_j)) ” &&
  “ (((live_w * 201) + live_j) < (201 * input_s)) ” &&
  “ (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value) ” &&
  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ”
  &&  (((input_text + ((live_i + live_j) * sizeof(INT)))) # Int |-> ((Znth (live_i + live_j) text_l (0 : Int))))
  ** (intArray.missing_i input_text (live_i + live_j) (0 : Int) input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (((input_ending + (live_i * sizeof(INT)))) # Int |-> (current_value))
  ** (intArray.mixed_missing_i input_ending live_i (0 : Int) 200 ending_cells)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)

noncomputable def max_words_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_w : Int) (live_j : Int) (live_len : Int) (live_ok : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (current_value : Int) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : ((0 : Int) <= live_i)) (PreH9 : (live_i < input_n)) (PreH10 : ((0 : Int) <= live_w)) (PreH11 : (live_w < input_s)) (PreH12 : (((@Zlength Int) (ending_values)) = live_i)) (PreH13 : forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201)))) (PreH14 : (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int))))) (PreH15 : (1 <= live_len)) (PreH16 : (live_len <= (input_n - live_i))) (PreH17 : (live_ok = 1)) (PreH18 : ((0 : Int) <= live_j)) (PreH19 : (live_j < live_len)) (PreH20 : ((0 : Int) <= (live_i + live_j))) (PreH21 : ((live_i + live_j) < input_n)) (PreH22 : ((0 : Int) <= ((live_w * 201) + live_j))) (PreH23 : (((live_w * 201) + live_j) < (201 * input_s))) (PreH24 : (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1))) (PreH25 : (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value)) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j)) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells)) (PreH29 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < input_n) ” &&
  “ ((0 : Int) <= live_w) ” &&
  “ (live_w < input_s) ” &&
  “ (((@Zlength Int) (ending_values)) = live_i) ” &&
  “ forall (word_index : Int), ((((0 : Int) <= word_index) ∧ (word_index < input_s)) -> ((1 <= ((@Znth Int) (word_index) (lengths_l) ((0 : Int)))) ∧ (((@Znth Int) (word_index) (lengths_l) ((0 : Int))) <= 201))) ” &&
  “ (live_len = ((@Znth Int) (live_w) (lengths_l) ((0 : Int)))) ” &&
  “ (1 <= live_len) ” &&
  “ (live_len <= (input_n - live_i)) ” &&
  “ (live_ok = 1) ” &&
  “ ((0 : Int) <= live_j) ” &&
  “ (live_j < live_len) ” &&
  “ ((0 : Int) <= (live_i + live_j)) ” &&
  “ ((live_i + live_j) < input_n) ” &&
  “ ((0 : Int) <= ((live_w * 201) + live_j)) ” &&
  “ (((live_w * 201) + live_j) < (201 * input_s)) ” &&
  “ (MixedPrefixCells ending_cells (ending_values ++ (current_value :: (@List.nil Int))) (live_i + 1)) ” &&
  “ (((@Znth (Option Int)) (live_i) (ending_cells) ((@Option.none Int))) = ((@Option.some Int) (current_value))) ” &&
  “ (EarliestEndScan text_l words_l lengths_l (ending_values ++ (current_value :: (@List.nil Int))) live_i live_w current_value) ” &&
  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) cnt_cells) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ”
  &&  (((input_words + (((live_w * 201) + live_j) * sizeof(INT)))) # Int |-> ((Znth ((live_w * 201) + live_j) words_l (0 : Int))))
  ** (intArray.missing_i input_words ((live_w * 201) + live_j) (0 : Int) (201 * input_s) words_l)
  ** (intArray.mixed_full input_ending 200 ending_cells)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)

noncomputable def max_words_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_cells : (List (Option Int))) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : ((0 : Int) <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : ((0 : Int) <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_cnt (201 * 201) cnt_cells)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  “ (live_r < 201) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells ending_values input_n) ” &&
  “ ((0 : Int) <= live_l) ” &&
  “ (live_l < 201) ” &&
  “ ((0 : Int) <= live_r) ” &&
  “ (live_r <= 201) ” &&
  “ (CountZeroInit cnt_cells live_l live_r) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ”
  &&  (((input_cnt + (((live_l * 201) + live_r) * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i input_cnt ((live_l * 201) + live_r) (0 : Int) (201 * 201) cnt_cells)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)

noncomputable def max_words_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((0 : Int) <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH18 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  “ (live_r < input_n) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells ending_values input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ ((0 : Int) <= live_l) ” &&
  “ (live_l < input_n) ” &&
  “ (live_l <= live_r) ” &&
  “ (live_r <= input_n) ” &&
  “ (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r) ” &&
  “ forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ”
  &&  (((input_cnt + ((((live_l + 1) * 201) + live_r) * sizeof(INT)))) # Int |-> ((Znth (((live_l + 1) * 201) + live_r) cnt_values (0 : Int))))
  ** (intArray.missing_i input_cnt (((live_l + 1) * 201) + live_r) (0 : Int) (201 * 201) cnt_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)

noncomputable def max_words_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_r < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : ((0 : Int) <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH18 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  “ (live_r < input_n) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells ending_values input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ ((0 : Int) <= live_l) ” &&
  “ (live_l < input_n) ” &&
  “ (live_l <= live_r) ” &&
  “ (live_r <= input_n) ” &&
  “ (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r) ” &&
  “ forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ”
  &&  (((input_ending + (live_l * sizeof(INT)))) # Int |-> ((Znth (live_l - (0 : Int)) ending_values (0 : Int))))
  ** (intArray.missing_i input_ending live_l (0 : Int) input_n ending_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)

noncomputable def max_words_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  “ ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) <= live_r) ” &&
  “ (live_r < input_n) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells ending_values input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ ((0 : Int) <= live_l) ” &&
  “ (live_l < input_n) ” &&
  “ (live_l <= live_r) ” &&
  “ (live_r <= input_n) ” &&
  “ (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r) ” &&
  “ forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ”
  &&  (((input_cnt + (((live_l * 201) + live_r) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i input_cnt ((live_l * 201) + live_r) (0 : Int) (201 * 201) cnt_values)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)

noncomputable def max_words_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_l : Int) (live_r : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : ((0 : Int) <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r)) (PreH19 : forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int)))) (PreH20 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells)) ,
  (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  “ ((Znth (live_l - (0 : Int)) ending_values (0 : Int)) > live_r) ” &&
  “ (live_r < input_n) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells ending_values input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ ((0 : Int) <= live_l) ” &&
  “ (live_l < input_n) ” &&
  “ (live_l <= live_r) ” &&
  “ (live_r <= input_n) ” &&
  “ (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r) ” &&
  “ forall (row_index : Int), (((1 <= row_index) ∧ (row_index <= input_n)) -> (((@Znth Int) ((((row_index * 201) + row_index) - 1)) (cnt_values) ((0 : Int))) = (0 : Int))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) dp_cells) ”
  &&  (((input_cnt + (((live_l * 201) + live_r) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i input_cnt ((live_l * 201) + live_r) (0 : Int) (201 * 201) cnt_values)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)

noncomputable def max_words_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_j : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_cells : (List (Option Int))) ,
forall (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : ((0 : Int) <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : ((0 : Int) <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.mixed_full input_dp (201 * 41) dp_cells)
|--
  “ (live_j < 41) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells ending_values input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1)) ” &&
  “ ((0 : Int) <= live_i) ” &&
  “ (live_i < 201) ” &&
  “ ((0 : Int) <= live_j) ” &&
  “ (live_j <= 41) ” &&
  “ (DPZeroInit dp_cells live_i live_j) ”
  &&  (((input_dp + (((live_i * 41) + live_j) * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i input_dp ((live_i * 41) + live_j) (0 : Int) (201 * 41) dp_cells)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)

noncomputable def max_words_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
|--
  “ (live_p = 1) ” &&
  “ (live_i <= input_n) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells ending_values input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1)) ” &&
  “ (((@Zlength Int) (dp_values)) = (201 * 41)) ” &&
  “ (1 <= live_p) ” &&
  “ (live_p <= input_k) ” &&
  “ (live_p <= live_i) ” &&
  “ (live_i <= (input_n + 1)) ” &&
  “ (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i) ” &&
  “ (DPTableFutureZero dp_values input_n input_k live_p) ”
  &&  (((input_cnt + (((((0 : Int) * 201) + live_i) - 1) * sizeof(INT)))) # Int |-> ((Znth ((((0 : Int) * 201) + live_i) - 1) cnt_values (0 : Int))))
  ** (intArray.missing_i input_cnt ((((0 : Int) * 201) + live_i) - 1) (0 : Int) (201 * 201) cnt_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_dp (201 * 41) dp_values)

noncomputable def max_words_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
|--
  “ (live_q <= (live_i - 1)) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells ending_values input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1)) ” &&
  “ (((@Zlength Int) (dp_values)) = (201 * 41)) ” &&
  “ (2 <= live_p) ” &&
  “ (live_p <= input_k) ” &&
  “ (live_p <= live_i) ” &&
  “ (live_i <= input_n) ” &&
  “ ((live_p - 1) <= live_q) ” &&
  “ (live_q <= live_i) ” &&
  “ (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i) ” &&
  “ (DPTableFutureZero dp_values input_n input_k live_p) ” &&
  “ (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best) ”
  &&  (((input_dp + ((((live_q * 41) + live_p) - 1) * sizeof(INT)))) # Int |-> ((Znth (((live_q * 41) + live_p) - 1) dp_values (0 : Int))))
  ** (intArray.missing_i input_dp (((live_q * 41) + live_p) - 1) (0 : Int) (201 * 41) dp_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)

noncomputable def max_words_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q <= (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_dp (201 * 41) dp_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
|--
  “ (live_q <= (live_i - 1)) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells ending_values input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1)) ” &&
  “ (((@Zlength Int) (dp_values)) = (201 * 41)) ” &&
  “ (2 <= live_p) ” &&
  “ (live_p <= input_k) ” &&
  “ (live_p <= live_i) ” &&
  “ (live_i <= input_n) ” &&
  “ ((live_p - 1) <= live_q) ” &&
  “ (live_q <= live_i) ” &&
  “ (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i) ” &&
  “ (DPTableFutureZero dp_values input_n input_k live_p) ” &&
  “ (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best) ”
  &&  (((input_cnt + ((((live_q * 201) + live_i) - 1) * sizeof(INT)))) # Int |-> ((Znth (((live_q * 201) + live_i) - 1) cnt_values (0 : Int))))
  ** (intArray.missing_i input_cnt (((live_q * 201) + live_i) - 1) (0 : Int) (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)

noncomputable def max_words_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Int) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH13 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH15 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_dp (201 * 41) dp_values)
|--
  “ (live_p = 1) ” &&
  “ (live_i <= input_n) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells ending_values input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1)) ” &&
  “ (((@Zlength Int) (dp_values)) = (201 * 41)) ” &&
  “ (1 <= live_p) ” &&
  “ (live_p <= input_k) ” &&
  “ (live_p <= live_i) ” &&
  “ (live_i <= (input_n + 1)) ” &&
  “ (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i) ” &&
  “ (DPTableFutureZero dp_values input_n input_k live_p) ”
  &&  (((input_dp + (((live_i * 41) + live_p) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i input_dp ((live_i * 41) + live_p) (0 : Int) (201 * 41) dp_values)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)

noncomputable def max_words_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_i : Int) (live_p : Int) (live_q : Int) (live_best : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_q > (live_i - 1))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i)) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p)) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
|--
  “ (live_q > (live_i - 1)) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells ending_values input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1)) ” &&
  “ (((@Zlength Int) (dp_values)) = (201 * 41)) ” &&
  “ (2 <= live_p) ” &&
  “ (live_p <= input_k) ” &&
  “ (live_p <= live_i) ” &&
  “ (live_i <= input_n) ” &&
  “ ((live_p - 1) <= live_q) ” &&
  “ (live_q <= live_i) ” &&
  “ (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i) ” &&
  “ (DPTableFutureZero dp_values input_n input_k live_p) ” &&
  “ (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best) ”
  &&  (((input_dp + (((live_i * 41) + live_p) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i input_dp ((live_i * 41) + live_p) (0 : Int) (201 * 41) dp_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)

noncomputable def max_words_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_n : Int) (input_k : Int) (input_s : Int) (input_text : Int) (input_words : Int) (input_lengths : Int) (input_ending : Int) (input_cnt : Int) (input_dp : Int) (text_l : (List Int)) (words_l : (List Int)) (lengths_l : (List Int)) (live_p : Int) (ending_cells : (List (Option Int))) (ending_values : (List Int)) (cnt_values : (List Int)) (dp_values : (List Int)) ,
forall (PreH1 : (live_p > input_k)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Int) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values)) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n)) (PreH12 : (((@Zlength Int) (cnt_values)) = (201 * 201))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1))) (PreH14 : (((@Zlength Int) (dp_values)) = (201 * 41))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= (input_k + 1))) (PreH17 : (DPTableDone text_l words_l lengths_l dp_values live_p input_n)) (PreH18 : ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p))) (PreH19 : (DPTableFutureZero dp_values input_n input_k live_p)) ,
  (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)
  ** (intArray.full input_dp (201 * 41) dp_values)
|--
  “ (live_p > input_k) ” &&
  “ (2 <= input_k) ” &&
  “ (input_k <= 40) ” &&
  “ (1 <= input_s) ” &&
  “ (input_s <= 6) ” &&
  “ (1 <= input_n) ” &&
  “ (input_n <= 200) ” &&
  “ (input_k <= input_n) ” &&
  “ (((@Zlength Int) (ending_values)) = input_n) ” &&
  “ (EarliestEnd text_l words_l lengths_l ending_values) ” &&
  “ (MixedPrefixCells ending_cells ending_values input_n) ” &&
  “ (((@Zlength Int) (cnt_values)) = (201 * 201)) ” &&
  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1)) ” &&
  “ (((@Zlength Int) (dp_values)) = (201 * 41)) ” &&
  “ (1 <= live_p) ” &&
  “ (live_p <= (input_k + 1)) ” &&
  “ (DPTableDone text_l words_l lengths_l dp_values live_p input_n) ” &&
  “ ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p)) ” &&
  “ (DPTableFutureZero dp_values input_n input_k live_p) ”
  &&  (((input_dp + (((input_n * 41) + input_k) * sizeof(INT)))) # Int |-> ((Znth ((input_n * 41) + input_k) dp_values (0 : Int))))
  ** (intArray.missing_i input_dp ((input_n * 41) + input_k) (0 : Int) (201 * 41) dp_values)
  ** (intArray.full input_text input_n text_l)
  ** (intArray.full input_words (201 * input_s) words_l)
  ** (intArray.full input_lengths input_s lengths_l)
  ** (intArray.seg input_ending (0 : Int) input_n ending_values)
  ** (intArray.undef_seg input_ending input_n 200)
  ** (intArray.full input_cnt (201 * 201) cnt_values)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_max_words_safety_wit_1 : max_words_safety_wit_1 (programVariables := programVariables)
  proof_of_max_words_safety_wit_2 : max_words_safety_wit_2 (programVariables := programVariables)
  proof_of_max_words_safety_wit_3 : max_words_safety_wit_3 (programVariables := programVariables)
  proof_of_max_words_safety_wit_4 : max_words_safety_wit_4 (programVariables := programVariables)
  proof_of_max_words_safety_wit_5 : max_words_safety_wit_5 (programVariables := programVariables)
  proof_of_max_words_safety_wit_6 : max_words_safety_wit_6 (programVariables := programVariables)
  proof_of_max_words_safety_wit_7 : max_words_safety_wit_7 (programVariables := programVariables)
  proof_of_max_words_safety_wit_8 : max_words_safety_wit_8 (programVariables := programVariables)
  proof_of_max_words_safety_wit_9 : max_words_safety_wit_9 (programVariables := programVariables)
  proof_of_max_words_safety_wit_10 : max_words_safety_wit_10 (programVariables := programVariables)
  proof_of_max_words_safety_wit_11 : max_words_safety_wit_11 (programVariables := programVariables)
  proof_of_max_words_safety_wit_12 : max_words_safety_wit_12 (programVariables := programVariables)
  proof_of_max_words_safety_wit_13 : max_words_safety_wit_13 (programVariables := programVariables)
  proof_of_max_words_safety_wit_14 : max_words_safety_wit_14 (programVariables := programVariables)
  proof_of_max_words_safety_wit_15 : max_words_safety_wit_15 (programVariables := programVariables)
  proof_of_max_words_safety_wit_16 : max_words_safety_wit_16 (programVariables := programVariables)
  proof_of_max_words_safety_wit_17 : max_words_safety_wit_17 (programVariables := programVariables)
  proof_of_max_words_safety_wit_18 : max_words_safety_wit_18 (programVariables := programVariables)
  proof_of_max_words_safety_wit_19 : max_words_safety_wit_19 (programVariables := programVariables)
  proof_of_max_words_safety_wit_20 : max_words_safety_wit_20 (programVariables := programVariables)
  proof_of_max_words_safety_wit_21 : max_words_safety_wit_21 (programVariables := programVariables)
  proof_of_max_words_safety_wit_22 : max_words_safety_wit_22 (programVariables := programVariables)
  proof_of_max_words_safety_wit_23 : max_words_safety_wit_23 (programVariables := programVariables)
  proof_of_max_words_safety_wit_24 : max_words_safety_wit_24 (programVariables := programVariables)
  proof_of_max_words_safety_wit_25 : max_words_safety_wit_25 (programVariables := programVariables)
  proof_of_max_words_safety_wit_26 : max_words_safety_wit_26 (programVariables := programVariables)
  proof_of_max_words_safety_wit_27 : max_words_safety_wit_27 (programVariables := programVariables)
  proof_of_max_words_safety_wit_28 : max_words_safety_wit_28 (programVariables := programVariables)
  proof_of_max_words_safety_wit_29 : max_words_safety_wit_29 (programVariables := programVariables)
  proof_of_max_words_safety_wit_30 : max_words_safety_wit_30 (programVariables := programVariables)
  proof_of_max_words_safety_wit_31 : max_words_safety_wit_31 (programVariables := programVariables)
  proof_of_max_words_safety_wit_32 : max_words_safety_wit_32 (programVariables := programVariables)
  proof_of_max_words_safety_wit_33 : max_words_safety_wit_33 (programVariables := programVariables)
  proof_of_max_words_safety_wit_34 : max_words_safety_wit_34 (programVariables := programVariables)
  proof_of_max_words_safety_wit_35 : max_words_safety_wit_35 (programVariables := programVariables)
  proof_of_max_words_safety_wit_36 : max_words_safety_wit_36 (programVariables := programVariables)
  proof_of_max_words_safety_wit_37 : max_words_safety_wit_37 (programVariables := programVariables)
  proof_of_max_words_safety_wit_38 : max_words_safety_wit_38 (programVariables := programVariables)
  proof_of_max_words_safety_wit_39 : max_words_safety_wit_39 (programVariables := programVariables)
  proof_of_max_words_safety_wit_40 : max_words_safety_wit_40 (programVariables := programVariables)
  proof_of_max_words_safety_wit_41 : max_words_safety_wit_41 (programVariables := programVariables)
  proof_of_max_words_safety_wit_42 : max_words_safety_wit_42 (programVariables := programVariables)
  proof_of_max_words_safety_wit_43 : max_words_safety_wit_43 (programVariables := programVariables)
  proof_of_max_words_safety_wit_44 : max_words_safety_wit_44 (programVariables := programVariables)
  proof_of_max_words_safety_wit_45 : max_words_safety_wit_45 (programVariables := programVariables)
  proof_of_max_words_safety_wit_46 : max_words_safety_wit_46 (programVariables := programVariables)
  proof_of_max_words_safety_wit_47 : max_words_safety_wit_47 (programVariables := programVariables)
  proof_of_max_words_safety_wit_48 : max_words_safety_wit_48 (programVariables := programVariables)
  proof_of_max_words_safety_wit_49 : max_words_safety_wit_49 (programVariables := programVariables)
  proof_of_max_words_safety_wit_50 : max_words_safety_wit_50 (programVariables := programVariables)
  proof_of_max_words_safety_wit_51 : max_words_safety_wit_51 (programVariables := programVariables)
  proof_of_max_words_safety_wit_52 : max_words_safety_wit_52 (programVariables := programVariables)
  proof_of_max_words_safety_wit_54 : max_words_safety_wit_54 (programVariables := programVariables)
  proof_of_max_words_safety_wit_55 : max_words_safety_wit_55 (programVariables := programVariables)
  proof_of_max_words_safety_wit_56 : max_words_safety_wit_56 (programVariables := programVariables)
  proof_of_max_words_safety_wit_57 : max_words_safety_wit_57 (programVariables := programVariables)
  proof_of_max_words_safety_wit_58 : max_words_safety_wit_58 (programVariables := programVariables)
  proof_of_max_words_safety_wit_59 : max_words_safety_wit_59 (programVariables := programVariables)
  proof_of_max_words_safety_wit_60 : max_words_safety_wit_60 (programVariables := programVariables)
  proof_of_max_words_safety_wit_61 : max_words_safety_wit_61 (programVariables := programVariables)
  proof_of_max_words_safety_wit_62 : max_words_safety_wit_62 (programVariables := programVariables)
  proof_of_max_words_safety_wit_63 : max_words_safety_wit_63 (programVariables := programVariables)
  proof_of_max_words_safety_wit_64 : max_words_safety_wit_64 (programVariables := programVariables)
  proof_of_max_words_safety_wit_65 : max_words_safety_wit_65 (programVariables := programVariables)
  proof_of_max_words_safety_wit_66 : max_words_safety_wit_66 (programVariables := programVariables)
  proof_of_max_words_safety_wit_67 : max_words_safety_wit_67 (programVariables := programVariables)
  proof_of_max_words_safety_wit_68 : max_words_safety_wit_68 (programVariables := programVariables)
  proof_of_max_words_safety_wit_69 : max_words_safety_wit_69 (programVariables := programVariables)
  proof_of_max_words_safety_wit_70 : max_words_safety_wit_70 (programVariables := programVariables)
  proof_of_max_words_safety_wit_71 : max_words_safety_wit_71 (programVariables := programVariables)
  proof_of_max_words_safety_wit_72 : max_words_safety_wit_72 (programVariables := programVariables)
  proof_of_max_words_safety_wit_73 : max_words_safety_wit_73 (programVariables := programVariables)
  proof_of_max_words_safety_wit_74 : max_words_safety_wit_74 (programVariables := programVariables)
  proof_of_max_words_safety_wit_75 : max_words_safety_wit_75 (programVariables := programVariables)
  proof_of_max_words_safety_wit_76 : max_words_safety_wit_76 (programVariables := programVariables)
  proof_of_max_words_safety_wit_77 : max_words_safety_wit_77 (programVariables := programVariables)
  proof_of_max_words_safety_wit_78 : max_words_safety_wit_78 (programVariables := programVariables)
  proof_of_max_words_safety_wit_79 : max_words_safety_wit_79 (programVariables := programVariables)
  proof_of_max_words_safety_wit_80 : max_words_safety_wit_80 (programVariables := programVariables)
  proof_of_max_words_safety_wit_81 : max_words_safety_wit_81 (programVariables := programVariables)
  proof_of_max_words_safety_wit_82 : max_words_safety_wit_82 (programVariables := programVariables)
  proof_of_max_words_safety_wit_83 : max_words_safety_wit_83 (programVariables := programVariables)
  proof_of_max_words_safety_wit_84 : max_words_safety_wit_84 (programVariables := programVariables)
  proof_of_max_words_safety_wit_85 : max_words_safety_wit_85 (programVariables := programVariables)
  proof_of_max_words_safety_wit_86 : max_words_safety_wit_86 (programVariables := programVariables)
  proof_of_max_words_safety_wit_87 : max_words_safety_wit_87 (programVariables := programVariables)
  proof_of_max_words_safety_wit_88 : max_words_safety_wit_88 (programVariables := programVariables)
  proof_of_max_words_safety_wit_89 : max_words_safety_wit_89 (programVariables := programVariables)
  proof_of_max_words_safety_wit_90 : max_words_safety_wit_90 (programVariables := programVariables)
  proof_of_max_words_safety_wit_91 : max_words_safety_wit_91 (programVariables := programVariables)
  proof_of_max_words_safety_wit_93 : max_words_safety_wit_93 (programVariables := programVariables)
  proof_of_max_words_safety_wit_94 : max_words_safety_wit_94 (programVariables := programVariables)
  proof_of_max_words_safety_wit_95 : max_words_safety_wit_95 (programVariables := programVariables)
  proof_of_max_words_safety_wit_96 : max_words_safety_wit_96 (programVariables := programVariables)
  proof_of_max_words_safety_wit_97 : max_words_safety_wit_97 (programVariables := programVariables)
  proof_of_max_words_safety_wit_98 : max_words_safety_wit_98 (programVariables := programVariables)
  proof_of_max_words_safety_wit_99 : max_words_safety_wit_99 (programVariables := programVariables)
  proof_of_max_words_safety_wit_100 : max_words_safety_wit_100 (programVariables := programVariables)
  proof_of_max_words_safety_wit_101 : max_words_safety_wit_101 (programVariables := programVariables)
  proof_of_max_words_safety_wit_102 : max_words_safety_wit_102 (programVariables := programVariables)
  proof_of_max_words_safety_wit_103 : max_words_safety_wit_103 (programVariables := programVariables)
  proof_of_max_words_safety_wit_104 : max_words_safety_wit_104 (programVariables := programVariables)
  proof_of_max_words_safety_wit_105 : max_words_safety_wit_105 (programVariables := programVariables)
  proof_of_max_words_safety_wit_106 : max_words_safety_wit_106 (programVariables := programVariables)
  proof_of_max_words_safety_wit_107 : max_words_safety_wit_107 (programVariables := programVariables)
  proof_of_max_words_safety_wit_108 : max_words_safety_wit_108 (programVariables := programVariables)
  proof_of_max_words_safety_wit_109 : max_words_safety_wit_109 (programVariables := programVariables)
  proof_of_max_words_safety_wit_110 : max_words_safety_wit_110 (programVariables := programVariables)
  proof_of_max_words_safety_wit_111 : max_words_safety_wit_111 (programVariables := programVariables)
  proof_of_max_words_safety_wit_112 : max_words_safety_wit_112 (programVariables := programVariables)
  proof_of_max_words_safety_wit_113 : max_words_safety_wit_113 (programVariables := programVariables)
  proof_of_max_words_safety_wit_114 : max_words_safety_wit_114 (programVariables := programVariables)
  proof_of_max_words_safety_wit_115 : max_words_safety_wit_115 (programVariables := programVariables)
  proof_of_max_words_safety_wit_116 : max_words_safety_wit_116 (programVariables := programVariables)
  proof_of_max_words_safety_wit_117 : max_words_safety_wit_117 (programVariables := programVariables)
  proof_of_max_words_safety_wit_118 : max_words_safety_wit_118 (programVariables := programVariables)
  proof_of_max_words_safety_wit_119 : max_words_safety_wit_119 (programVariables := programVariables)
  proof_of_max_words_safety_wit_120 : max_words_safety_wit_120 (programVariables := programVariables)
  proof_of_max_words_safety_wit_121 : max_words_safety_wit_121 (programVariables := programVariables)
  proof_of_max_words_entail_wit_4 : max_words_entail_wit_4 (programVariables := programVariables)
  proof_of_max_words_entail_wit_6_1 : max_words_entail_wit_6_1 (programVariables := programVariables)
  proof_of_max_words_entail_wit_6_2 : max_words_entail_wit_6_2 (programVariables := programVariables)
  proof_of_max_words_entail_wit_6_3 : max_words_entail_wit_6_3 (programVariables := programVariables)
  proof_of_max_words_entail_wit_10 : max_words_entail_wit_10 (programVariables := programVariables)
  proof_of_max_words_entail_wit_18 : max_words_entail_wit_18 (programVariables := programVariables)
  proof_of_max_words_entail_wit_22 : max_words_entail_wit_22 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_1 : max_words_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_2 : max_words_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_3 : max_words_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_4 : max_words_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_5 : max_words_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_6 : max_words_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_7 : max_words_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_8 : max_words_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_9 : max_words_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_10 : max_words_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_11 : max_words_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_12 : max_words_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_13 : max_words_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_14 : max_words_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_15 : max_words_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_max_words_partial_solve_wit_16 : max_words_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_max_words_safety_wit_53 : max_words_safety_wit_53 (programVariables := programVariables)
  proof_of_max_words_safety_wit_92 : max_words_safety_wit_92 (programVariables := programVariables)
  proof_of_max_words_entail_wit_1 : max_words_entail_wit_1 (programVariables := programVariables)
  proof_of_max_words_entail_wit_2 : max_words_entail_wit_2 (programVariables := programVariables)
  proof_of_max_words_entail_wit_3 : max_words_entail_wit_3 (programVariables := programVariables)
  proof_of_max_words_entail_wit_5 : max_words_entail_wit_5 (programVariables := programVariables)
  proof_of_max_words_entail_wit_7_1 : max_words_entail_wit_7_1 (programVariables := programVariables)
  proof_of_max_words_entail_wit_7_2 : max_words_entail_wit_7_2 (programVariables := programVariables)
  proof_of_max_words_entail_wit_7_3 : max_words_entail_wit_7_3 (programVariables := programVariables)
  proof_of_max_words_entail_wit_7_4 : max_words_entail_wit_7_4 (programVariables := programVariables)
  proof_of_max_words_entail_wit_7_5 : max_words_entail_wit_7_5 (programVariables := programVariables)
  proof_of_max_words_entail_wit_8 : max_words_entail_wit_8 (programVariables := programVariables)
  proof_of_max_words_entail_wit_9 : max_words_entail_wit_9 (programVariables := programVariables)
  proof_of_max_words_entail_wit_11 : max_words_entail_wit_11 (programVariables := programVariables)
  proof_of_max_words_entail_wit_12 : max_words_entail_wit_12 (programVariables := programVariables)
  proof_of_max_words_entail_wit_13 : max_words_entail_wit_13 (programVariables := programVariables)
  proof_of_max_words_entail_wit_14 : max_words_entail_wit_14 (programVariables := programVariables)
  proof_of_max_words_entail_wit_15_1 : max_words_entail_wit_15_1 (programVariables := programVariables)
  proof_of_max_words_entail_wit_15_2 : max_words_entail_wit_15_2 (programVariables := programVariables)
  proof_of_max_words_entail_wit_16 : max_words_entail_wit_16 (programVariables := programVariables)
  proof_of_max_words_entail_wit_17 : max_words_entail_wit_17 (programVariables := programVariables)
  proof_of_max_words_entail_wit_19 : max_words_entail_wit_19 (programVariables := programVariables)
  proof_of_max_words_entail_wit_20 : max_words_entail_wit_20 (programVariables := programVariables)
  proof_of_max_words_entail_wit_21 : max_words_entail_wit_21 (programVariables := programVariables)
  proof_of_max_words_entail_wit_23 : max_words_entail_wit_23 (programVariables := programVariables)
  proof_of_max_words_entail_wit_24_1 : max_words_entail_wit_24_1 (programVariables := programVariables)
  proof_of_max_words_entail_wit_24_2 : max_words_entail_wit_24_2 (programVariables := programVariables)
  proof_of_max_words_entail_wit_25_1 : max_words_entail_wit_25_1 (programVariables := programVariables)
  proof_of_max_words_entail_wit_25_2 : max_words_entail_wit_25_2 (programVariables := programVariables)
  proof_of_max_words_entail_wit_26 : max_words_entail_wit_26 (programVariables := programVariables)
  proof_of_max_words_return_wit_1 : max_words_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.NOIP.y2001.P1026.P1026_goal
