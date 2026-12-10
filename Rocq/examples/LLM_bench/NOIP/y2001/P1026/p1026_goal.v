From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2001.P1026.p1026_lib.
Local Open Scope sac.
From SimpleC.Verification.BuiltIn Require Import int_array_strategy_goal.
From SimpleC.Verification.BuiltIn Require Import int_array_strategy_proof.
From SimpleC.Verification.BuiltIn Require Import undef_int_array_strategy_goal.
From SimpleC.Verification.BuiltIn Require Import undef_int_array_strategy_proof.
From SimpleC.Verification.BuiltIn Require Import mixed_int_array_strategy_goal.
From SimpleC.Verification.BuiltIn Require Import mixed_int_array_strategy_proof.

(*----- Function max_words -----*)

Definition max_words_safety_wit_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (initial_ending_cells: (@list (@option Z))) (initial_cnt_cells: (@list (@option Z))) (initial_dp_cells: (@list (@option Z))) (n: Z) (k: Z) (s: Z) (text: Z) (words: Z) (lengths: Z) (ending: Z) (cnt: Z) (dp: Z)  (PreH1 : (n = input_n)) (PreH2 : (k = input_k)) (PreH3 : (s = input_s)) (PreH4 : (text = input_text)) (PreH5 : (words = input_words)) (PreH6 : (lengths = input_lengths)) (PreH7 : (ending = input_ending)) (PreH8 : (cnt = input_cnt)) (PreH9 : (dp = input_dp)) (PreH10 : (2 <= input_k)) (PreH11 : (input_k <= 40)) (PreH12 : (1 <= input_s)) (PreH13 : (input_s <= 6)) (PreH14 : (1 <= input_n)) (PreH15 : (input_n <= 200)) (PreH16 : (input_k <= input_n)) (PreH17 : (((@Zlength Z) (text_l)) = input_n)) (PreH18 : (((@Zlength Z) (lengths_l)) = input_s)) (PreH19 : (((@Zlength Z) (words_l)) = (201 * input_s ))) (PreH20 : forall (character_index : Z), (((0 <= character_index) /\ (character_index < input_n)) -> ((0 <= ((@Znth Z) (character_index) (text_l) (0))) /\ (((@Znth Z) (character_index) (text_l) (0)) <= 25)))) (PreH21 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> (((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)) /\ forall (character_index : Z), ((((0 <= character_index) /\ (character_index < ((@Znth Z) (word_index) (lengths_l) (0)))) /\ (character_index < 200)) -> ((0 <= ((@Znth Z) (((word_index * 201 ) + character_index )) (words_l) (0))) /\ (((@Znth Z) (((word_index * 201 ) + character_index )) (words_l) (0)) <= 25)))))) (PreH22 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) initial_ending_cells )) (PreH23 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) initial_cnt_cells )) (PreH24 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) initial_dp_cells )),
  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_ending 200 initial_ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) initial_cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) initial_dp_cells )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_words_safety_wit_2 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_i < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i <= input_n)) (PreH11 : (((@Zlength Z) (ending_values)) = live_i)) (PreH12 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )) (PreH15 : (MixedPrefixCells ending_cells ending_values live_i )) (PreH16 : (EarliestEndPrefix text_l words_l lengths_l ending_values live_i )),
  (IntArray.mixed_full input_ending 200 ((@replace_Znth (@option Z)) (live_i) (((@Some Z) (input_n))) (ending_cells)) )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_words_safety_wit_3 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_w < input_s)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w <= input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH16 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH17 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH18 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |-> (Znth live_w lengths_l 0))
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (201 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 201) ”
.

Definition max_words_safety_wit_4 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth live_w lengths_l 0) <> 201)) (PreH2 : (live_w < input_s)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (0 <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : (0 <= live_w)) (PreH13 : (live_w <= input_s)) (PreH14 : (((@Zlength Z) (ending_values)) = live_i)) (PreH15 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH16 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH17 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH18 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |-> (Znth live_w lengths_l 0))
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ ((input_n - live_i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (input_n - live_i )) ”
.

Definition max_words_safety_wit_5 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth live_w lengths_l 0) <= (input_n - live_i ))) (PreH2 : ((Znth live_w lengths_l 0) <> 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH18 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH21 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |-> (Znth live_w lengths_l 0))
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_6 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth live_w lengths_l 0) <= (input_n - live_i ))) (PreH2 : ((Znth live_w lengths_l 0) <> 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH18 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH21 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |-> (Znth live_w lengths_l 0))
  **  ((( &( "ok" ) )) # Int  |-> 1)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_words_safety_wit_7 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (0 <= live_i)) (PreH9 : (live_i < input_n)) (PreH10 : (0 <= live_w)) (PreH11 : (live_w < input_s)) (PreH12 : (((@Zlength Z) (ending_values)) = live_i)) (PreH13 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH14 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH15 : (1 <= live_len)) (PreH16 : (live_len <= (input_n - live_i ))) (PreH17 : (live_ok = 1)) (PreH18 : (0 <= live_j)) (PreH19 : (live_j < live_len)) (PreH20 : (0 <= (live_i + live_j ))) (PreH21 : ((live_i + live_j ) < input_n)) (PreH22 : (0 <= ((live_w * 201 ) + live_j ))) (PreH23 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (((live_w * 201 ) + live_j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((live_w * 201 ) + live_j )) ”
.

Definition max_words_safety_wit_8 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (0 <= live_i)) (PreH9 : (live_i < input_n)) (PreH10 : (0 <= live_w)) (PreH11 : (live_w < input_s)) (PreH12 : (((@Zlength Z) (ending_values)) = live_i)) (PreH13 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH14 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH15 : (1 <= live_len)) (PreH16 : (live_len <= (input_n - live_i ))) (PreH17 : (live_ok = 1)) (PreH18 : (0 <= live_j)) (PreH19 : (live_j < live_len)) (PreH20 : (0 <= (live_i + live_j ))) (PreH21 : ((live_i + live_j ) < input_n)) (PreH22 : (0 <= ((live_w * 201 ) + live_j ))) (PreH23 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ ((live_w * 201 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_w * 201 )) ”
.

Definition max_words_safety_wit_9 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (0 <= live_i)) (PreH9 : (live_i < input_n)) (PreH10 : (0 <= live_w)) (PreH11 : (live_w < input_s)) (PreH12 : (((@Zlength Z) (ending_values)) = live_i)) (PreH13 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH14 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH15 : (1 <= live_len)) (PreH16 : (live_len <= (input_n - live_i ))) (PreH17 : (live_ok = 1)) (PreH18 : (0 <= live_j)) (PreH19 : (live_j < live_len)) (PreH20 : (0 <= (live_i + live_j ))) (PreH21 : ((live_i + live_j ) < input_n)) (PreH22 : (0 <= ((live_w * 201 ) + live_j ))) (PreH23 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ ((live_i + live_j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_i + live_j )) ”
.

Definition max_words_safety_wit_10 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (0 <= live_i)) (PreH9 : (live_i < input_n)) (PreH10 : (0 <= live_w)) (PreH11 : (live_w < input_s)) (PreH12 : (((@Zlength Z) (ending_values)) = live_i)) (PreH13 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH14 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH15 : (1 <= live_len)) (PreH16 : (live_len <= (input_n - live_i ))) (PreH17 : (live_ok = 1)) (PreH18 : (0 <= live_j)) (PreH19 : (live_j < live_len)) (PreH20 : (0 <= (live_i + live_j ))) (PreH21 : ((live_i + live_j ) < input_n)) (PreH22 : (0 <= ((live_w * 201 ) + live_j ))) (PreH23 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (201 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 201) ”
.

Definition max_words_safety_wit_11 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_i + live_j ) text_l 0) <> (Znth ((live_w * 201 ) + live_j ) words_l 0))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i ))) (PreH18 : (live_ok = 1)) (PreH19 : (0 <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : (0 <= (live_i + live_j ))) (PreH22 : ((live_i + live_j ) < input_n)) (PreH23 : (0 <= ((live_w * 201 ) + live_j ))) (PreH24 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH25 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH26 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH30 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_words_safety_wit_12 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_i + live_j ) text_l 0) = (Znth ((live_w * 201 ) + live_j ) words_l 0))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i ))) (PreH18 : (live_ok = 1)) (PreH19 : (0 <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : (0 <= (live_i + live_j ))) (PreH22 : ((live_i + live_j ) < input_n)) (PreH23 : (0 <= ((live_w * 201 ) + live_j ))) (PreH24 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH25 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH26 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH30 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ ((live_j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_j + 1 )) ”
.

Definition max_words_safety_wit_13 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_i + live_j ) text_l 0) = (Znth ((live_w * 201 ) + live_j ) words_l 0))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i ))) (PreH18 : (live_ok = 1)) (PreH19 : (0 <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : (0 <= (live_i + live_j ))) (PreH22 : ((live_i + live_j ) < input_n)) (PreH23 : (0 <= ((live_w * 201 ) + live_j ))) (PreH24 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH25 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH26 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH30 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_14 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_ok <> 0)) (PreH2 : (live_j >= live_len)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (0 <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : (0 <= live_w)) (PreH13 : (live_w < input_s)) (PreH14 : (((@Zlength Z) (ending_values)) = live_i)) (PreH15 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH16 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH17 : (1 <= live_len)) (PreH18 : (live_len <= (input_n - live_i ))) (PreH19 : (live_ok = 1)) (PreH20 : (0 <= live_j)) (PreH21 : (live_j <= live_len)) (PreH22 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH23 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH24 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH25 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH26 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH27 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (((live_i + live_len ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((live_i + live_len ) - 1 )) ”
.

Definition max_words_safety_wit_15 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_ok <> 0)) (PreH2 : (live_j >= live_len)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (0 <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : (0 <= live_w)) (PreH13 : (live_w < input_s)) (PreH14 : (((@Zlength Z) (ending_values)) = live_i)) (PreH15 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH16 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH17 : (1 <= live_len)) (PreH18 : (live_len <= (input_n - live_i ))) (PreH19 : (live_ok = 1)) (PreH20 : (0 <= live_j)) (PreH21 : (live_j <= live_len)) (PreH22 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH23 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH24 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH25 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH26 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH27 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ ((live_i + live_len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_i + live_len )) ”
.

Definition max_words_safety_wit_16 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_ok <> 0)) (PreH2 : (live_j >= live_len)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (0 <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : (0 <= live_w)) (PreH13 : (live_w < input_s)) (PreH14 : (((@Zlength Z) (ending_values)) = live_i)) (PreH15 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH16 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH17 : (1 <= live_len)) (PreH18 : (live_len <= (input_n - live_i ))) (PreH19 : (live_ok = 1)) (PreH20 : (0 <= live_j)) (PreH21 : (live_j <= live_len)) (PreH22 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH23 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH24 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH25 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH26 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH27 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_17 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_ok = 0)) (PreH2 : (live_j >= live_len)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (0 <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : (0 <= live_w)) (PreH13 : (live_w < input_s)) (PreH14 : (((@Zlength Z) (ending_values)) = live_i)) (PreH15 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH16 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH17 : (1 <= live_len)) (PreH18 : (live_len <= (input_n - live_i ))) (PreH19 : (live_ok = 1)) (PreH20 : (0 <= live_j)) (PreH21 : (live_j <= live_len)) (PreH22 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH23 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH24 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH25 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH26 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH27 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ False ”
.

Definition max_words_safety_wit_18 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) < current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (((live_i + live_len ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((live_i + live_len ) - 1 )) ”
.

Definition max_words_safety_wit_19 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) < current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ ((live_i + live_len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_i + live_len )) ”
.

Definition max_words_safety_wit_20 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) < current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_21 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) < current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> ((live_i + live_len ) - 1 ))
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ ((live_w + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_w + 1 )) ”
.

Definition max_words_safety_wit_22 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) < current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> ((live_i + live_len ) - 1 ))
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_23 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_i + live_j ) text_l 0) <> (Znth ((live_w * 201 ) + live_j ) words_l 0))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i ))) (PreH18 : (live_ok = 1)) (PreH19 : (0 <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : (0 <= (live_i + live_j ))) (PreH22 : ((live_i + live_j ) < input_n)) (PreH23 : (0 <= ((live_w * 201 ) + live_j ))) (PreH24 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH25 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH26 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH30 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ ((live_w + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_w + 1 )) ”
.

Definition max_words_safety_wit_24 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_i + live_j ) text_l 0) <> (Znth ((live_w * 201 ) + live_j ) words_l 0))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i ))) (PreH18 : (live_ok = 1)) (PreH19 : (0 <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : (0 <= (live_i + live_j ))) (PreH22 : ((live_i + live_j ) < input_n)) (PreH23 : (0 <= ((live_w * 201 ) + live_j ))) (PreH24 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH25 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH26 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH30 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_25 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) >= current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ ((live_w + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_w + 1 )) ”
.

Definition max_words_safety_wit_26 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) >= current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_27 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth live_w lengths_l 0) = 201)) (PreH2 : (live_w < input_s)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (0 <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : (0 <= live_w)) (PreH13 : (live_w <= input_s)) (PreH14 : (((@Zlength Z) (ending_values)) = live_i)) (PreH15 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH16 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH17 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH18 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |-> (Znth live_w lengths_l 0))
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ ((live_w + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_w + 1 )) ”
.

Definition max_words_safety_wit_28 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth live_w lengths_l 0) = 201)) (PreH2 : (live_w < input_s)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (0 <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : (0 <= live_w)) (PreH13 : (live_w <= input_s)) (PreH14 : (((@Zlength Z) (ending_values)) = live_i)) (PreH15 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH16 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH17 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH18 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |-> (Znth live_w lengths_l 0))
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_29 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth live_w lengths_l 0) > (input_n - live_i ))) (PreH2 : ((Znth live_w lengths_l 0) <> 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH18 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH21 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |-> (Znth live_w lengths_l 0))
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ ((live_w + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_w + 1 )) ”
.

Definition max_words_safety_wit_30 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth live_w lengths_l 0) > (input_n - live_i ))) (PreH2 : ((Znth live_w lengths_l 0) <> 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH18 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH21 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |-> (Znth live_w lengths_l 0))
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_31 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_w >= input_s)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w <= input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH16 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH17 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH18 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ ((live_i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_i + 1 )) ”
.

Definition max_words_safety_wit_32 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_w >= input_s)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w <= input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH16 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH17 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH18 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "w" ) )) # Int  |-> live_w)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_33 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_i >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i <= input_n)) (PreH11 : (((@Zlength Z) (ending_values)) = live_i)) (PreH12 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )) (PreH15 : (MixedPrefixCells ending_cells ending_values live_i )) (PreH16 : (EarliestEndPrefix text_l words_l lengths_l ending_values live_i )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_words_safety_wit_34 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (((@Zlength Z) (ending_values)) = input_n)) (PreH9 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH10 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH11 : (0 <= live_l)) (PreH12 : (live_l <= 201)) (PreH13 : (CountZeroInit cnt_cells live_l 0 )) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (201 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 201) ”
.

Definition max_words_safety_wit_35 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_l < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l <= 201)) (PreH14 : (CountZeroInit cnt_cells live_l 0 )) (PreH15 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_words_safety_wit_36 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (((@Zlength Z) (ending_values)) = input_n)) (PreH9 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH10 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH11 : (0 <= live_l)) (PreH12 : (live_l < 201)) (PreH13 : (0 <= live_r)) (PreH14 : (live_r <= 201)) (PreH15 : (CountZeroInit cnt_cells live_l live_r )) (PreH16 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (201 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 201) ”
.

Definition max_words_safety_wit_37 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_l + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_l + 1 )) ”
.

Definition max_words_safety_wit_38 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_39 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_cnt (201 * 201 ) ((@replace_Znth (@option Z)) (((live_l * 201 ) + live_r )) (((@Some Z) (0))) (cnt_cells)) )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_r + 1 )) ”
.

Definition max_words_safety_wit_40 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_cnt (201 * 201 ) ((@replace_Znth (@option Z)) (((live_l * 201 ) + live_r )) (((@Some Z) (0))) (cnt_cells)) )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_41 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((live_l * 201 ) + live_r ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((live_l * 201 ) + live_r )) ”
.

Definition max_words_safety_wit_42 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_l * 201 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_l * 201 )) ”
.

Definition max_words_safety_wit_43 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (201 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 201) ”
.

Definition max_words_safety_wit_44 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_words_safety_wit_45 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_l >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l <= 201)) (PreH14 : (CountZeroInit cnt_cells live_l 0 )) (PreH15 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((input_n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (input_n - 1 )) ”
.

Definition max_words_safety_wit_46 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_l >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l <= 201)) (PreH14 : (CountZeroInit cnt_cells live_l 0 )) (PreH15 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_47 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (((@Zlength Z) (ending_values)) = input_n)) (PreH9 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH10 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH11 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH12 : ((-1) <= live_l)) (PreH13 : (live_l <= (input_n - 1 ))) (PreH14 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l )) (PreH15 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH16 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_words_safety_wit_48 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (0 <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH18 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((((live_l + 1 ) * 201 ) + live_r ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((live_l + 1 ) * 201 ) + live_r )) ”
.

Definition max_words_safety_wit_49 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (0 <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH18 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((live_l + 1 ) * 201 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((live_l + 1 ) * 201 )) ”
.

Definition max_words_safety_wit_50 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (0 <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH18 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_l + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_l + 1 )) ”
.

Definition max_words_safety_wit_51 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (0 <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH18 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_52 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (0 <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH18 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (201 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 201) ”
.

Definition max_words_safety_wit_53 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> (Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 )) ”
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> (Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 )) ”
).

Definition max_words_safety_wit_53_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> (Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 ) <= INT_MAX) ”
.

Definition max_words_safety_wit_53_split_goal_2 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> (Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((INT_MIN) <= ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 )) ”
.

Definition max_words_safety_wit_54 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> (Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_55 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> (Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((live_l * 201 ) + live_r ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((live_l * 201 ) + live_r )) ”
.

Definition max_words_safety_wit_56 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 ))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((live_l * 201 ) + live_r ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((live_l * 201 ) + live_r )) ”
.

Definition max_words_safety_wit_57 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> (Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_l * 201 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_l * 201 )) ”
.

Definition max_words_safety_wit_58 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 ))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_l * 201 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_l * 201 )) ”
.

Definition max_words_safety_wit_59 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 ))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (201 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 201) ”
.

Definition max_words_safety_wit_60 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> (Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (201 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 201) ”
.

Definition max_words_safety_wit_61 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_cnt (201 * 201 ) ((@replace_Znth Z) (((live_l * 201 ) + live_r )) (((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 )) (cnt_values)) )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 ))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_r + 1 )) ”
.

Definition max_words_safety_wit_62 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_cnt (201 * 201 ) ((@replace_Znth Z) (((live_l * 201 ) + live_r )) (((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 )) (cnt_values)) )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 ))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_63 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_cnt (201 * 201 ) ((@replace_Znth Z) (((live_l * 201 ) + live_r )) ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0)) (cnt_values)) )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> (Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_r + 1 )) ”
.

Definition max_words_safety_wit_64 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_cnt (201 * 201 ) ((@replace_Znth Z) (((live_l * 201 ) + live_r )) ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0)) (cnt_values)) )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> (Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_65 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (0 <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH18 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_l - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_l - 1 )) ”
.

Definition max_words_safety_wit_66 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (0 <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH18 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_67 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_l < 0)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1 ))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l )) (PreH16 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "l" ) )) # Int  |-> live_l)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_words_safety_wit_68 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (((@Zlength Z) (ending_values)) = input_n)) (PreH9 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH10 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH11 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH12 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH13 : (0 <= live_i)) (PreH14 : (live_i <= 201)) (PreH15 : (DPZeroInit dp_cells live_i 0 )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (201 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 201) ”
.

Definition max_words_safety_wit_69 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_i < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i <= 201)) (PreH16 : (DPZeroInit dp_cells live_i 0 )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_words_safety_wit_70 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (((@Zlength Z) (ending_values)) = input_n)) (PreH9 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH10 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH11 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH12 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH13 : (0 <= live_i)) (PreH14 : (live_i < 201)) (PreH15 : (0 <= live_j)) (PreH16 : (live_j <= 41)) (PreH17 : (DPZeroInit dp_cells live_i live_j )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (41 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 41) ”
.

Definition max_words_safety_wit_71 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j >= 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_i + 1 )) ”
.

Definition max_words_safety_wit_72 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j >= 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_73 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  (IntArray.mixed_full input_dp (201 * 41 ) ((@replace_Znth (@option Z)) (((live_i * 41 ) + live_j )) (((@Some Z) (0))) (dp_cells)) )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_j + 1 )) ”
.

Definition max_words_safety_wit_74 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  (IntArray.mixed_full input_dp (201 * 41 ) ((@replace_Znth (@option Z)) (((live_i * 41 ) + live_j )) (((@Some Z) (0))) (dp_cells)) )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_75 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((live_i * 41 ) + live_j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((live_i * 41 ) + live_j )) ”
.

Definition max_words_safety_wit_76 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_i * 41 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_i * 41 )) ”
.

Definition max_words_safety_wit_77 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (41 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 41) ”
.

Definition max_words_safety_wit_78 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_words_safety_wit_79 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_i >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i <= 201)) (PreH16 : (DPZeroInit dp_cells live_i 0 )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_80 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_i <= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1 ))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_words_safety_wit_81 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_i <= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1 ))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_82 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((((0 * 201 ) + live_i ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 * 201 ) + live_i ) - 1 )) ”
.

Definition max_words_safety_wit_83 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((0 * 201 ) + live_i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 * 201 ) + live_i )) ”
.

Definition max_words_safety_wit_84 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((0 * 201 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 * 201 )) ”
.

Definition max_words_safety_wit_85 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_words_safety_wit_86 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (201 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 201) ”
.

Definition max_words_safety_wit_87 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_88 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p <> 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_p - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_p - 1 )) ”
.

Definition max_words_safety_wit_89 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p <> 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_90 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (((@Zlength Z) (ending_values)) = input_n)) (PreH9 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH10 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH11 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH12 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH13 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH14 : (2 <= live_p)) (PreH15 : (live_p <= input_k)) (PreH16 : (live_p <= live_i)) (PreH17 : (live_i <= input_n)) (PreH18 : ((live_p - 1 ) <= live_q)) (PreH19 : (live_q <= live_i)) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH22 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_i - 1 )) ”
.

Definition max_words_safety_wit_91 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (((@Zlength Z) (ending_values)) = input_n)) (PreH9 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH10 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH11 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH12 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH13 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH14 : (2 <= live_p)) (PreH15 : (live_p <= input_k)) (PreH16 : (live_p <= live_i)) (PreH17 : (live_i <= input_n)) (PreH18 : ((live_p - 1 ) <= live_q)) (PreH19 : (live_q <= live_i)) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH22 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_92 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) )) ”
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) )) ”
).

Definition max_words_safety_wit_92_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) <= INT_MAX) ”
.

Definition max_words_safety_wit_92_split_goal_2 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((INT_MIN) <= ((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) )) ”
.

Definition max_words_safety_wit_93 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((((live_q * 201 ) + live_i ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((live_q * 201 ) + live_i ) - 1 )) ”
.

Definition max_words_safety_wit_94 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((live_q * 201 ) + live_i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((live_q * 201 ) + live_i )) ”
.

Definition max_words_safety_wit_95 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_q * 201 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_q * 201 )) ”
.

Definition max_words_safety_wit_96 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((((live_q * 41 ) + live_p ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((live_q * 41 ) + live_p ) - 1 )) ”
.

Definition max_words_safety_wit_97 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((live_q * 41 ) + live_p ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((live_q * 41 ) + live_p )) ”
.

Definition max_words_safety_wit_98 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_q * 41 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_q * 41 )) ”
.

Definition max_words_safety_wit_99 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (41 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 41) ”
.

Definition max_words_safety_wit_100 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_101 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (201 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 201) ”
.

Definition max_words_safety_wit_102 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_103 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) > live_best)) (PreH2 : (live_q <= (live_i - 1 ))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1 ) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> ((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ))
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> ((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_q + 1 )) ”
.

Definition max_words_safety_wit_104 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) > live_best)) (PreH2 : (live_q <= (live_i - 1 ))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1 ) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> ((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ))
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> ((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_105 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) <= live_best)) (PreH2 : (live_q <= (live_i - 1 ))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1 ) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> ((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_q + 1 )) ”
.

Definition max_words_safety_wit_106 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) <= live_best)) (PreH2 : (live_q <= (live_i - 1 ))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1 ) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |-> ((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ))
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_107 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q > (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((live_i * 41 ) + live_p ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((live_i * 41 ) + live_p )) ”
.

Definition max_words_safety_wit_108 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> (Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0))
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((live_i * 41 ) + live_p ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((live_i * 41 ) + live_p )) ”
.

Definition max_words_safety_wit_109 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q > (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_i * 41 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_i * 41 )) ”
.

Definition max_words_safety_wit_110 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> (Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0))
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_i * 41 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_i * 41 )) ”
.

Definition max_words_safety_wit_111 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> (Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0))
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (41 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 41) ”
.

Definition max_words_safety_wit_112 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q > (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (41 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 41) ”
.

Definition max_words_safety_wit_113 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (IntArray.full input_dp (201 * 41 ) ((@replace_Znth Z) (((live_i * 41 ) + live_p )) ((Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0)) (dp_values)) )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> (Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0))
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_i + 1 )) ”
.

Definition max_words_safety_wit_114 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (IntArray.full input_dp (201 * 41 ) ((@replace_Znth Z) (((live_i * 41 ) + live_p )) ((Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0)) (dp_values)) )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> (Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0))
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_115 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q > (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_dp (201 * 41 ) ((@replace_Znth Z) (((live_i * 41 ) + live_p )) (live_best) (dp_values)) )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_i + 1 )) ”
.

Definition max_words_safety_wit_116 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q > (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_dp (201 * 41 ) ((@replace_Znth Z) (((live_i * 41 ) + live_p )) (live_best) (dp_values)) )
  **  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_117 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_i > input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1 ))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((live_p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (live_p + 1 )) ”
.

Definition max_words_safety_wit_118 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_i > input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1 ))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "i" ) )) # Int  |-> live_i)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_words_safety_wit_119 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p > input_k)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= (input_k + 1 ))) (PreH17 : (DPTableDone text_l words_l lengths_l dp_values live_p input_n )) (PreH18 : ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p ))) (PreH19 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (((input_n * 41 ) + input_k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((input_n * 41 ) + input_k )) ”
.

Definition max_words_safety_wit_120 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p > input_k)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= (input_k + 1 ))) (PreH17 : (DPTableDone text_l words_l lengths_l dp_values live_p input_n )) (PreH18 : ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p ))) (PreH19 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ ((input_n * 41 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (input_n * 41 )) ”
.

Definition max_words_safety_wit_121 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p > input_k)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= (input_k + 1 ))) (PreH17 : (DPTableDone text_l words_l lengths_l dp_values live_p input_n )) (PreH18 : ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p ))) (PreH19 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  ((( &( "p" ) )) # Int  |-> live_p)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Int  |->_)
|--
  “ (41 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 41) ”
.

Definition max_words_entail_wit_1 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (initial_ending_cells: (@list (@option Z))) (initial_cnt_cells: (@list (@option Z))) (initial_dp_cells: (@list (@option Z))) (n: Z) (k: Z) (s: Z) (text: Z) (words: Z) (lengths: Z) (ending: Z) (cnt: Z) (dp: Z)  (PreH1 : (n = input_n)) (PreH2 : (k = input_k)) (PreH3 : (s = input_s)) (PreH4 : (text = input_text)) (PreH5 : (words = input_words)) (PreH6 : (lengths = input_lengths)) (PreH7 : (ending = input_ending)) (PreH8 : (cnt = input_cnt)) (PreH9 : (dp = input_dp)) (PreH10 : (2 <= input_k)) (PreH11 : (input_k <= 40)) (PreH12 : (1 <= input_s)) (PreH13 : (input_s <= 6)) (PreH14 : (1 <= input_n)) (PreH15 : (input_n <= 200)) (PreH16 : (input_k <= input_n)) (PreH17 : (((@Zlength Z) (text_l)) = input_n)) (PreH18 : (((@Zlength Z) (lengths_l)) = input_s)) (PreH19 : (((@Zlength Z) (words_l)) = (201 * input_s ))) (PreH20 : forall (character_index : Z), (((0 <= character_index) /\ (character_index < input_n)) -> ((0 <= ((@Znth Z) (character_index) (text_l) (0))) /\ (((@Znth Z) (character_index) (text_l) (0)) <= 25)))) (PreH21 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> (((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)) /\ forall (character_index : Z), ((((0 <= character_index) /\ (character_index < ((@Znth Z) (word_index) (lengths_l) (0)))) /\ (character_index < 200)) -> ((0 <= ((@Znth Z) (((word_index * 201 ) + character_index )) (words_l) (0))) /\ (((@Znth Z) (((word_index * 201 ) + character_index )) (words_l) (0)) <= 25)))))) (PreH22 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) initial_ending_cells )) (PreH23 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) initial_cnt_cells )) (PreH24 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) initial_dp_cells )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_ending 200 initial_ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) initial_cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) initial_dp_cells )
|--
  EX (ending_cells: (@list (@option Z)))  (ending_values: (@list Z))  (cnt_cells: (@list (@option Z)))  (dp_cells: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = 0) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values 0 ) ”
  &&  “ (EarliestEndPrefix text_l words_l lengths_l ending_values 0 ) ”
  &&  ((( &( "n" ) )) # Int  |-> input_n)
  **  ((( &( "k" ) )) # Int  |-> input_k)
  **  ((( &( "s" ) )) # Int  |-> input_s)
  **  ((( &( "text" ) )) # Ptr  |-> input_text)
  **  ((( &( "words" ) )) # Ptr  |-> input_words)
  **  ((( &( "lengths" ) )) # Ptr  |-> input_lengths)
  **  ((( &( "ending" ) )) # Ptr  |-> input_ending)
  **  ((( &( "cnt" ) )) # Ptr  |-> input_cnt)
  **  ((( &( "dp" ) )) # Ptr  |-> input_dp)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (initial_ending_cells: (@list (@option Z))) (initial_cnt_cells: (@list (@option Z))) (initial_dp_cells: (@list (@option Z))) (n: Z) (k: Z) (s: Z) (text: Z) (words: Z) (lengths: Z) (ending: Z) (cnt: Z) (dp: Z)  (PreH1 : (n = input_n)) (PreH2 : (k = input_k)) (PreH3 : (s = input_s)) (PreH4 : (text = input_text)) (PreH5 : (words = input_words)) (PreH6 : (lengths = input_lengths)) (PreH7 : (ending = input_ending)) (PreH8 : (cnt = input_cnt)) (PreH9 : (dp = input_dp)) (PreH10 : (2 <= input_k)) (PreH11 : (input_k <= 40)) (PreH12 : (1 <= input_s)) (PreH13 : (input_s <= 6)) (PreH14 : (1 <= input_n)) (PreH15 : (input_n <= 200)) (PreH16 : (input_k <= input_n)) (PreH17 : (((@Zlength Z) (text_l)) = input_n)) (PreH18 : (((@Zlength Z) (lengths_l)) = input_s)) (PreH19 : (((@Zlength Z) (words_l)) = (201 * input_s ))) (PreH20 : forall (character_index : Z), (((0 <= character_index) /\ (character_index < input_n)) -> ((0 <= ((@Znth Z) (character_index) (text_l) (0))) /\ (((@Znth Z) (character_index) (text_l) (0)) <= 25)))) (PreH21 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> (((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)) /\ forall (character_index : Z), ((((0 <= character_index) /\ (character_index < ((@Znth Z) (word_index) (lengths_l) (0)))) /\ (character_index < 200)) -> ((0 <= ((@Znth Z) (((word_index * 201 ) + character_index )) (words_l) (0))) /\ (((@Znth Z) (((word_index * 201 ) + character_index )) (words_l) (0)) <= 25)))))) (PreH22 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) initial_ending_cells )) (PreH23 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) initial_cnt_cells )) (PreH24 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) initial_dp_cells )),
  TT && emp 
|--
  EX (ending_values: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (text_l))) ”
  &&  “ (((@Zlength Z) (ending_values)) = 0) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < ((@Zlength Z) (lengths_l)))) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (MixedPrefixCells initial_ending_cells ending_values 0 ) ”
  &&  “ (EarliestEndPrefix text_l words_l lengths_l ending_values 0 ) ”
  &&  emp
).

Definition max_words_entail_wit_2 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_i < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i <= input_n)) (PreH11 : (((@Zlength Z) (ending_values)) = live_i)) (PreH12 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )) (PreH15 : (MixedPrefixCells ending_cells ending_values live_i )) (PreH16 : (EarliestEndPrefix text_l words_l lengths_l ending_values live_i )),
  (IntArray.mixed_full input_ending 200 ((@replace_Znth (@option Z)) (live_i) (((@Some Z) (input_n))) (ending_cells)) )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (current_value: Z)  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= input_s) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (MixedPrefixCells ending_cells_2 ((@app Z) (ending_values_2) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells_2) ((@None Z))) = ((@Some Z) (current_value))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values_2) (((@cons Z) (current_value) ((@nil Z))))) live_i 0 current_value ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells_2 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  `(Inhabited (@option Z)) (PreH1 : (live_i < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i <= input_n)) (PreH11 : (((@Zlength Z) (ending_values)) = live_i)) (PreH12 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )) (PreH15 : (MixedPrefixCells ending_cells ending_values live_i )) (PreH16 : (EarliestEndPrefix text_l words_l lengths_l ending_values live_i )),
  TT && emp 
|--
  EX (v1: Z) ,
  “ ((Znth ((@Zlength Z) (ending_values)) ((@replace_Znth (@option Z)) (((@Zlength Z) (ending_values))) (((@Some Z) (input_n))) (ending_cells)) inhabitant) = ((@Some Z) (v1))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= input_s) ”
  &&  “ (MixedPrefixCells ((@replace_Znth (@option Z)) (((@Zlength Z) (ending_values))) (((@Some Z) (input_n))) (ending_cells)) ((@app Z) (ending_values) (((@cons Z) (v1) ((@nil Z))))) (((@Zlength Z) (ending_values)) + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (((@Zlength Z) (ending_values))) (((@replace_Znth (@option Z)) (((@Zlength Z) (ending_values))) (((@Some Z) (input_n))) (ending_cells))) ((@None Z))) = ((@Some Z) (v1))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (v1) ((@nil Z))))) ((@Zlength Z) (ending_values)) 0 v1 ) ”
  &&  emp
).

Definition max_words_entail_wit_3 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth live_w lengths_l 0) <= (input_n - live_i ))) (PreH2 : ((Znth live_w lengths_l 0) <> 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH18 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH21 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (current_value_2: Z)  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= live_w) ”
  &&  “ (live_w < input_s) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ ((Znth live_w lengths_l 0) = ((@Znth Z) (live_w) (lengths_l) (0))) ”
  &&  “ (1 <= (Znth live_w lengths_l 0)) ”
  &&  “ ((Znth live_w lengths_l 0) <= (input_n - live_i )) ”
  &&  “ (1 = 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (Znth live_w lengths_l 0)) ”
  &&  “ ((0 < (Znth live_w lengths_l 0)) -> (((live_i + 0 ) < input_n) /\ (((live_w * 201 ) + 0 ) < (201 * input_s )))) ”
  &&  “ (MixedPrefixCells ending_cells_2 ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells_2) ((@None Z))) = ((@Some Z) (current_value_2))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) live_i live_w current_value_2 ) ”
  &&  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w 0 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value_2)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells_2 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  `(Inhabited (@option Z)) (PreH1 : ((Znth live_w lengths_l 0) <= (input_n - live_i ))) (PreH2 : ((Znth live_w lengths_l 0) <> 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH18 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH21 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  TT && emp 
|--
  EX (v1: Z) ,
  “ ((Znth ((@Zlength Z) (ending_values)) ending_cells inhabitant) = ((@Some Z) (v1))) ”
  &&  “ ((Znth live_w lengths_l 0) = ((@Znth Z) (live_w) (lengths_l) (0))) ”
  &&  “ (1 <= (Znth live_w lengths_l 0)) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (Znth live_w lengths_l 0)) ”
  &&  “ ((0 < (Znth live_w lengths_l 0)) -> (((((@Zlength Z) (ending_values)) + 0 ) < input_n) /\ (((live_w * 201 ) + 0 ) < (201 * input_s )))) ”
  &&  “ (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (v1) ((@nil Z))))) (((@Zlength Z) (ending_values)) + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (((@Zlength Z) (ending_values))) (ending_cells) ((@None Z))) = ((@Some Z) (v1))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (v1) ((@nil Z))))) ((@Zlength Z) (ending_values)) live_w v1 ) ”
  &&  “ (PrefixMatchChecked text_l words_l lengths_l ((@Zlength Z) (ending_values)) live_w 0 ) ”
  &&  emp
).

Definition max_words_entail_wit_4 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j < live_len)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i ))) (PreH18 : (live_ok = 1)) (PreH19 : (0 <= live_j)) (PreH20 : (live_j <= live_len)) (PreH21 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH22 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH23 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH24 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH25 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH26 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH27 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (current_value_2: Z)  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= live_w) ”
  &&  “ (live_w < input_s) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (live_len = ((@Znth Z) (live_w) (lengths_l) (0))) ”
  &&  “ (1 <= live_len) ”
  &&  “ (live_len <= (input_n - live_i )) ”
  &&  “ (live_ok = 1) ”
  &&  “ (0 <= live_j) ”
  &&  “ (live_j < live_len) ”
  &&  “ (0 <= (live_i + live_j )) ”
  &&  “ ((live_i + live_j ) < input_n) ”
  &&  “ (0 <= ((live_w * 201 ) + live_j )) ”
  &&  “ (((live_w * 201 ) + live_j ) < (201 * input_s )) ”
  &&  “ (MixedPrefixCells ending_cells_2 ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells_2) ((@None Z))) = ((@Some Z) (current_value_2))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) live_i live_w current_value_2 ) ”
  &&  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value_2)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells_2 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
.

Definition max_words_entail_wit_5 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_i + live_j ) text_l 0) = (Znth ((live_w * 201 ) + live_j ) words_l 0))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i ))) (PreH18 : (live_ok = 1)) (PreH19 : (0 <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : (0 <= (live_i + live_j ))) (PreH22 : ((live_i + live_j ) < input_n)) (PreH23 : (0 <= ((live_w * 201 ) + live_j ))) (PreH24 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH25 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH26 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH30 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (current_value_2: Z)  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= live_w) ”
  &&  “ (live_w < input_s) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (live_len = ((@Znth Z) (live_w) (lengths_l) (0))) ”
  &&  “ (1 <= live_len) ”
  &&  “ (live_len <= (input_n - live_i )) ”
  &&  “ (live_ok = 1) ”
  &&  “ (0 <= (live_j + 1 )) ”
  &&  “ ((live_j + 1 ) <= live_len) ”
  &&  “ (((live_j + 1 ) < live_len) -> (((live_i + (live_j + 1 ) ) < input_n) /\ (((live_w * 201 ) + (live_j + 1 ) ) < (201 * input_s )))) ”
  &&  “ (MixedPrefixCells ending_cells_2 ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells_2) ((@None Z))) = ((@Some Z) (current_value_2))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) live_i live_w current_value_2 ) ”
  &&  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w (live_j + 1 ) ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value_2)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells_2 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  `(Inhabited (@option Z)) (PreH1 : ((Znth (live_i + live_j ) text_l 0) = (Znth ((live_w * 201 ) + live_j ) words_l 0))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i ))) (PreH18 : (live_ok = 1)) (PreH19 : (0 <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : (0 <= (live_i + live_j ))) (PreH22 : ((live_i + live_j ) < input_n)) (PreH23 : (0 <= ((live_w * 201 ) + live_j ))) (PreH24 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH25 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH26 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH30 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  TT && emp 
|--
  EX (v1: Z) ,
  “ ((Znth ((@Zlength Z) (ending_values)) ending_cells inhabitant) = ((@Some Z) (v1))) ”
  &&  “ (0 <= (live_j + 1 )) ”
  &&  “ ((live_j + 1 ) <= ((@Znth Z) (live_w) (lengths_l) (0))) ”
  &&  “ (((live_j + 1 ) < ((@Znth Z) (live_w) (lengths_l) (0))) -> (((((@Zlength Z) (ending_values)) + (live_j + 1 ) ) < input_n) /\ (((live_w * 201 ) + (live_j + 1 ) ) < (201 * input_s )))) ”
  &&  “ (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (v1) ((@nil Z))))) (((@Zlength Z) (ending_values)) + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (((@Zlength Z) (ending_values))) (ending_cells) ((@None Z))) = ((@Some Z) (v1))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (v1) ((@nil Z))))) ((@Zlength Z) (ending_values)) live_w v1 ) ”
  &&  “ (PrefixMatchChecked text_l words_l lengths_l ((@Zlength Z) (ending_values)) live_w (live_j + 1 ) ) ”
  &&  emp
).

Definition max_words_entail_wit_6_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_i + live_j ) text_l 0) <> (Znth ((live_w * 201 ) + live_j ) words_l 0))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i ))) (PreH18 : (live_ok = 1)) (PreH19 : (0 <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : (0 <= (live_i + live_j ))) (PreH22 : ((live_i + live_j ) < input_n)) (PreH23 : (0 <= ((live_w * 201 ) + live_j ))) (PreH24 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH25 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH26 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH30 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  “ ((Znth (live_i + live_j ) text_l 0) <> (Znth ((live_w * 201 ) + live_j ) words_l 0)) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= live_w) ”
  &&  “ (live_w < input_s) ”
  &&  “ (((@Zlength Z) (ending_values)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (live_len = ((@Znth Z) (live_w) (lengths_l) (0))) ”
  &&  “ (1 <= live_len) ”
  &&  “ (live_len <= (input_n - live_i )) ”
  &&  “ (live_ok = 1) ”
  &&  “ (0 <= live_j) ”
  &&  “ (live_j < live_len) ”
  &&  “ (0 <= (live_i + live_j )) ”
  &&  “ ((live_i + live_j ) < input_n) ”
  &&  “ (0 <= ((live_w * 201 ) + live_j )) ”
  &&  “ (((live_w * 201 ) + live_j ) < (201 * input_s )) ”
  &&  “ (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value ) ”
  &&  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
.

Definition max_words_entail_wit_6_2 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_ok = 0)) (PreH2 : (live_j >= live_len)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (0 <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : (0 <= live_w)) (PreH13 : (live_w < input_s)) (PreH14 : (((@Zlength Z) (ending_values)) = live_i)) (PreH15 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH16 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH17 : (1 <= live_len)) (PreH18 : (live_len <= (input_n - live_i ))) (PreH19 : (live_ok = 1)) (PreH20 : (0 <= live_j)) (PreH21 : (live_j <= live_len)) (PreH22 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH23 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH24 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH25 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH26 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH27 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  (EX (live_ok_2: Z)  (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (current_value_2: Z)  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ ((Znth (live_i + live_j ) text_l 0) <> (Znth ((live_w * 201 ) + live_j ) words_l 0)) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= live_w) ”
  &&  “ (live_w < input_s) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (live_len = ((@Znth Z) (live_w) (lengths_l) (0))) ”
  &&  “ (1 <= live_len) ”
  &&  “ (live_len <= (input_n - live_i )) ”
  &&  “ (live_ok_2 = 1) ”
  &&  “ (0 <= live_j) ”
  &&  “ (live_j < live_len) ”
  &&  “ (0 <= (live_i + live_j )) ”
  &&  “ ((live_i + live_j ) < input_n) ”
  &&  “ (0 <= ((live_w * 201 ) + live_j )) ”
  &&  “ (((live_w * 201 ) + live_j ) < (201 * input_s )) ”
  &&  “ (MixedPrefixCells ending_cells_2 ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells_2) ((@None Z))) = ((@Some Z) (current_value_2))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) live_i live_w current_value_2 ) ”
  &&  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells_2 )
  **  (IntArray.full input_text input_n text_l )
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 ))
  ||
  (“ (((live_i + live_len ) - 1 ) >= current_value) ”
  &&  “ (live_ok <> 0) ”
  &&  “ (live_j >= live_len) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= live_w) ”
  &&  “ (live_w < input_s) ”
  &&  “ (((@Zlength Z) (ending_values)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (live_len = ((@Znth Z) (live_w) (lengths_l) (0))) ”
  &&  “ (1 <= live_len) ”
  &&  “ (live_len <= (input_n - live_i )) ”
  &&  “ (live_ok = 1) ”
  &&  “ (0 <= live_j) ”
  &&  “ (live_j <= live_len) ”
  &&  “ ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s )))) ”
  &&  “ (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value ) ”
  &&  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells ))
.

Definition max_words_entail_wit_6_3 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) >= current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  “ (((live_i + live_len ) - 1 ) >= current_value) ”
  &&  “ (live_ok <> 0) ”
  &&  “ (live_j >= live_len) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= live_w) ”
  &&  “ (live_w < input_s) ”
  &&  “ (((@Zlength Z) (ending_values)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (live_len = ((@Znth Z) (live_w) (lengths_l) (0))) ”
  &&  “ (1 <= live_len) ”
  &&  “ (live_len <= (input_n - live_i )) ”
  &&  “ (live_ok = 1) ”
  &&  “ (0 <= live_j) ”
  &&  “ (live_j <= live_len) ”
  &&  “ ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s )))) ”
  &&  “ (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value ) ”
  &&  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
.

Definition max_words_entail_wit_7_1 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) < current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> ((live_i + live_len ) - 1 ))
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (current_value_2: Z)  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= (live_w + 1 )) ”
  &&  “ ((live_w + 1 ) <= input_s) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (MixedPrefixCells ending_cells_2 ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells_2) ((@None Z))) = ((@Some Z) (current_value_2))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) live_i (live_w + 1 ) current_value_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value_2)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells_2 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) < current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  TT && emp 
|--
  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (((live_i + live_len ) - 1 )) ((@nil Z))))) live_i (live_w + 1 ) ((live_i + live_len ) - 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (((live_i + live_len ) - 1 )))) ”
  &&  “ (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (((live_i + live_len ) - 1 )) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  emp
).

Definition max_words_entail_wit_7_1_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) < current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (((live_i + live_len ) - 1 )) ((@nil Z))))) live_i (live_w + 1 ) ((live_i + live_len ) - 1 ) )
.

Definition max_words_entail_wit_7_1_split_goal_2 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) < current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (((live_i + live_len ) - 1 ))))
.

Definition max_words_entail_wit_7_1_split_goal_3 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) < current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (((live_i + live_len ) - 1 )) ((@nil Z))))) (live_i + 1 ) )
.

Definition max_words_entail_wit_7_2 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_i + live_j ) text_l 0) <> (Znth ((live_w * 201 ) + live_j ) words_l 0))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i ))) (PreH18 : (live_ok = 1)) (PreH19 : (0 <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : (0 <= (live_i + live_j ))) (PreH22 : ((live_i + live_j ) < input_n)) (PreH23 : (0 <= ((live_w * 201 ) + live_j ))) (PreH24 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH25 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH26 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH30 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (current_value_2: Z)  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= (live_w + 1 )) ”
  &&  “ ((live_w + 1 ) <= input_s) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (MixedPrefixCells ending_cells_2 ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells_2) ((@None Z))) = ((@Some Z) (current_value_2))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) live_i (live_w + 1 ) current_value_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value_2)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells_2 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  `(Inhabited (@option Z)) (PreH1 : ((Znth (live_i + live_j ) text_l 0) <> (Znth ((live_w * 201 ) + live_j ) words_l 0))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w < input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH16 : (1 <= live_len)) (PreH17 : (live_len <= (input_n - live_i ))) (PreH18 : (live_ok = 1)) (PreH19 : (0 <= live_j)) (PreH20 : (live_j < live_len)) (PreH21 : (0 <= (live_i + live_j ))) (PreH22 : ((live_i + live_j ) < input_n)) (PreH23 : (0 <= ((live_w * 201 ) + live_j ))) (PreH24 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH25 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH26 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH27 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH28 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH30 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  TT && emp 
|--
  EX (v1: Z) ,
  “ ((Znth ((@Zlength Z) (ending_values)) ending_cells inhabitant) = ((@Some Z) (v1))) ”
  &&  “ (0 <= (live_w + 1 )) ”
  &&  “ ((live_w + 1 ) <= input_s) ”
  &&  “ (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (v1) ((@nil Z))))) (((@Zlength Z) (ending_values)) + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (((@Zlength Z) (ending_values))) (ending_cells) ((@None Z))) = ((@Some Z) (v1))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (v1) ((@nil Z))))) ((@Zlength Z) (ending_values)) (live_w + 1 ) v1 ) ”
  &&  emp
).

Definition max_words_entail_wit_7_3 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) >= current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "j" ) )) # Int  |-> live_j)
  **  ((( &( "len" ) )) # Int  |-> live_len)
  **  ((( &( "ok" ) )) # Int  |-> live_ok)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (current_value_2: Z)  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= (live_w + 1 )) ”
  &&  “ ((live_w + 1 ) <= input_s) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (MixedPrefixCells ending_cells_2 ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells_2) ((@None Z))) = ((@Some Z) (current_value_2))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) live_i (live_w + 1 ) current_value_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value_2)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells_2 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
  **  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) >= current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  TT && emp 
|--
  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i (live_w + 1 ) current_value ) ”
  &&  emp
).

Definition max_words_entail_wit_7_3_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (((live_i + live_len ) - 1 ) >= current_value)) (PreH2 : (live_ok <> 0)) (PreH3 : (live_j >= live_len)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w < input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH18 : (1 <= live_len)) (PreH19 : (live_len <= (input_n - live_i ))) (PreH20 : (live_ok = 1)) (PreH21 : (0 <= live_j)) (PreH22 : (live_j <= live_len)) (PreH23 : ((live_j < live_len) -> (((live_i + live_j ) < input_n) /\ (((live_w * 201 ) + live_j ) < (201 * input_s ))))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i (live_w + 1 ) current_value )
.

Definition max_words_entail_wit_7_4 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth live_w lengths_l 0) = 201)) (PreH2 : (live_w < input_s)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (0 <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : (0 <= live_w)) (PreH13 : (live_w <= input_s)) (PreH14 : (((@Zlength Z) (ending_values)) = live_i)) (PreH15 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH16 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH17 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH18 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |-> (Znth live_w lengths_l 0))
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (current_value_2: Z)  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= (live_w + 1 )) ”
  &&  “ ((live_w + 1 ) <= input_s) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (MixedPrefixCells ending_cells_2 ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells_2) ((@None Z))) = ((@Some Z) (current_value_2))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) live_i (live_w + 1 ) current_value_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value_2)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells_2 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
  **  ((( &( "len" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  `(Inhabited (@option Z)) (PreH1 : ((Znth live_w lengths_l 0) = 201)) (PreH2 : (live_w < input_s)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (0 <= live_i)) (PreH11 : (live_i < input_n)) (PreH12 : (0 <= live_w)) (PreH13 : (live_w <= input_s)) (PreH14 : (((@Zlength Z) (ending_values)) = live_i)) (PreH15 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH16 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH17 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH18 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  TT && emp 
|--
  EX (v1: Z) ,
  “ ((Znth ((@Zlength Z) (ending_values)) ending_cells inhabitant) = ((@Some Z) (v1))) ”
  &&  “ (0 <= (live_w + 1 )) ”
  &&  “ ((live_w + 1 ) <= input_s) ”
  &&  “ (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (v1) ((@nil Z))))) (((@Zlength Z) (ending_values)) + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (((@Zlength Z) (ending_values))) (ending_cells) ((@None Z))) = ((@Some Z) (v1))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (v1) ((@nil Z))))) ((@Zlength Z) (ending_values)) (live_w + 1 ) v1 ) ”
  &&  emp
).

Definition max_words_entail_wit_7_5 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth live_w lengths_l 0) > (input_n - live_i ))) (PreH2 : ((Znth live_w lengths_l 0) <> 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH18 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH21 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "len" ) )) # Int  |-> (Znth live_w lengths_l 0))
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (current_value_2: Z)  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= (live_w + 1 )) ”
  &&  “ ((live_w + 1 ) <= input_s) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (MixedPrefixCells ending_cells_2 ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells_2) ((@None Z))) = ((@Some Z) (current_value_2))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values_2) (((@cons Z) (current_value_2) ((@nil Z))))) live_i (live_w + 1 ) current_value_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value_2)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells_2 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
  **  ((( &( "len" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  `(Inhabited (@option Z)) (PreH1 : ((Znth live_w lengths_l 0) > (input_n - live_i ))) (PreH2 : ((Znth live_w lengths_l 0) <> 201)) (PreH3 : (live_w < input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH18 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH21 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  TT && emp 
|--
  EX (v1: Z) ,
  “ ((Znth ((@Zlength Z) (ending_values)) ending_cells inhabitant) = ((@Some Z) (v1))) ”
  &&  “ (0 <= (live_w + 1 )) ”
  &&  “ ((live_w + 1 ) <= input_s) ”
  &&  “ (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (v1) ((@nil Z))))) (((@Zlength Z) (ending_values)) + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (((@Zlength Z) (ending_values))) (ending_cells) ((@None Z))) = ((@Some Z) (v1))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (v1) ((@nil Z))))) ((@Zlength Z) (ending_values)) (live_w + 1 ) v1 ) ”
  &&  emp
).

Definition max_words_entail_wit_8 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_w >= input_s)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w <= input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH16 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH17 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH18 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "w" ) )) # Int  |-> live_w)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= (live_i + 1 )) ”
  &&  “ ((live_i + 1 ) <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = (live_i + 1 )) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells_2 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 (live_i + 1 ) ) ”
  &&  “ (EarliestEndPrefix text_l words_l lengths_l ending_values_2 (live_i + 1 ) ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells_2 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
  **  ((( &( "w" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_ending: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (current_value <= INT_MAX)) (PreH2 : (current_value >= INT_MIN)) (PreH3 : (live_w >= input_s)) (PreH4 : (2 <= input_k)) (PreH5 : (input_k <= 40)) (PreH6 : (1 <= input_s)) (PreH7 : (input_s <= 6)) (PreH8 : (1 <= input_n)) (PreH9 : (input_n <= 200)) (PreH10 : (input_k <= input_n)) (PreH11 : (0 <= live_i)) (PreH12 : (live_i < input_n)) (PreH13 : (0 <= live_w)) (PreH14 : (live_w <= input_s)) (PreH15 : (((@Zlength Z) (ending_values)) = live_i)) (PreH16 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH17 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH18 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH19 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH21 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z)) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= (live_i + 1 )) ”
  &&  “ ((live_i + 1 ) <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = (live_i + 1 )) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 (live_i + 1 ) ) ”
  &&  “ (EarliestEndPrefix text_l words_l lengths_l ending_values_2 (live_i + 1 ) ) ”
  &&  (IntArray.mixed_full input_ending 200 ending_cells_2 )
).

Definition max_words_entail_wit_9 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_i >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i <= input_n)) (PreH11 : (((@Zlength Z) (ending_values)) = live_i)) (PreH12 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )) (PreH15 : (MixedPrefixCells ending_cells ending_values live_i )) (PreH16 : (EarliestEndPrefix text_l words_l lengths_l ending_values live_i )),
  ((( &( "i" ) )) # Int  |-> live_i)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 201) ”
  &&  “ (CountZeroInit cnt_cells_2 0 0 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
  **  ((( &( "i" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_ending: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_i >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i <= input_n)) (PreH11 : (((@Zlength Z) (ending_values)) = live_i)) (PreH12 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )) (PreH15 : (MixedPrefixCells ending_cells ending_values live_i )) (PreH16 : (EarliestEndPrefix text_l words_l lengths_l ending_values live_i )),
  (IntArray.mixed_full input_ending 200 ending_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z)) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 201) ”
  &&  “ (CountZeroInit cnt_cells 0 0 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
).

Definition max_words_entail_wit_10 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_l < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l <= 201)) (PreH14 : (CountZeroInit cnt_cells live_l 0 )) (PreH15 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (0 <= live_l) ”
  &&  “ (live_l < 201) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 201) ”
  &&  “ (CountZeroInit cnt_cells_2 live_l 0 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
.

Definition max_words_entail_wit_11 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (0 <= (live_l + 1 )) ”
  &&  “ ((live_l + 1 ) <= 201) ”
  &&  “ (CountZeroInit cnt_cells_2 (live_l + 1 ) 0 ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
  **  ((( &( "r" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  TT && emp 
|--
  “ (CountZeroInit cnt_cells (live_l + 1 ) 0 ) ”
  &&  emp
).

Definition max_words_entail_wit_11_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (CountZeroInit cnt_cells (live_l + 1 ) 0 )
.

Definition max_words_entail_wit_12 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_cnt (201 * 201 ) ((@replace_Znth (@option Z)) (((live_l * 201 ) + live_r )) (((@Some Z) (0))) (cnt_cells)) )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_cells_2: (@list (@option Z)))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (0 <= live_l) ”
  &&  “ (live_l < 201) ”
  &&  “ (0 <= (live_r + 1 )) ”
  &&  “ ((live_r + 1 ) <= 201) ”
  &&  “ (CountZeroInit cnt_cells_2 live_l (live_r + 1 ) ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  TT && emp 
|--
  “ (CountZeroInit ((@replace_Znth (@option Z)) (((live_l * 201 ) + live_r )) (((@Some Z) (0))) (cnt_cells)) live_l (live_r + 1 ) ) ”
  &&  emp
).

Definition max_words_entail_wit_12_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (CountZeroInit ((@replace_Znth (@option Z)) (((live_l * 201 ) + live_r )) (((@Some Z) (0))) (cnt_cells)) live_l (live_r + 1 ) )
.

Definition max_words_entail_wit_13 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_l >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l <= 201)) (PreH14 : (CountZeroInit cnt_cells live_l 0 )) (PreH15 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values: (@list Z))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values)) = (201 * 201 )) ”
  &&  “ ((-1) <= (input_n - 1 )) ”
  &&  “ ((input_n - 1 ) <= (input_n - 1 )) ”
  &&  “ (IntervalTableReady text_l words_l lengths_l ending_values_2 cnt_values (input_n - 1 ) ) ”
  &&  “ forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_cnt: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_l >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l <= 201)) (PreH14 : (CountZeroInit cnt_cells live_l 0 )) (PreH15 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (cnt_values: (@list Z)) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values)) = (201 * 201 )) ”
  &&  “ ((-1) <= (input_n - 1 )) ”
  &&  “ ((input_n - 1 ) <= (input_n - 1 )) ”
  &&  “ (IntervalTableReady text_l words_l lengths_l ending_values cnt_values (input_n - 1 ) ) ”
  &&  “ forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  (IntArray.full input_cnt (201 * 201 ) cnt_values )
).

Definition max_words_entail_wit_14 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_l >= 0)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1 ))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l )) (PreH16 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (0 <= live_l) ”
  &&  “ (live_l < input_n) ”
  &&  “ (live_l <= live_l) ”
  &&  “ (live_l <= input_n) ”
  &&  “ (IntervalRowProgress text_l words_l lengths_l ending_values_2 cnt_values_2 live_l live_l ) ”
  &&  “ forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values_2) (0)) = 0)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_l >= 0)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1 ))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l )) (PreH16 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  TT && emp 
|--
  “ (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_l ) ”
  &&  emp
).

Definition max_words_entail_wit_14_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_l >= 0)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1 ))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l )) (PreH16 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_l )
.

Definition max_words_entail_wit_15_1 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_cnt (201 * 201 ) ((@replace_Znth Z) (((live_l * 201 ) + live_r )) (((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 )) (cnt_values)) )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "v" ) )) # Int  |-> ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 ))
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (0 <= live_l) ”
  &&  “ (live_l < input_n) ”
  &&  “ (live_l <= (live_r + 1 )) ”
  &&  “ ((live_r + 1 ) <= input_n) ”
  &&  “ (IntervalRowProgress text_l words_l lengths_l ending_values_2 cnt_values_2 live_l (live_r + 1 ) ) ”
  &&  “ forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values_2) (0)) = 0)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
  **  ((( &( "v" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  TT && emp 
|--
  “ forall (row_index : Z), (((1 <= row_index) /\ (row_index <= ((@Zlength Z) (ending_values)))) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (((@replace_Znth Z) (((live_l * 201 ) + live_r )) (((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 )) (cnt_values))) (0)) = 0)) ”
  &&  “ (IntervalRowProgress text_l words_l lengths_l ending_values ((@replace_Znth Z) (((live_l * 201 ) + live_r )) (((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 )) (cnt_values)) live_l (live_r + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((live_l * 201 ) + live_r )) (((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 )) (cnt_values)))) = (201 * 201 )) ”
  &&  emp
).

Definition max_words_entail_wit_15_1_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  forall (row_index : Z), (((1 <= row_index) /\ (row_index <= ((@Zlength Z) (ending_values)))) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (((@replace_Znth Z) (((live_l * 201 ) + live_r )) (((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 )) (cnt_values))) (0)) = 0))
.

Definition max_words_entail_wit_15_1_split_goal_2 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntervalRowProgress text_l words_l lengths_l ending_values ((@replace_Znth Z) (((live_l * 201 ) + live_r )) (((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 )) (cnt_values)) live_l (live_r + 1 ) )
.

Definition max_words_entail_wit_15_1_split_goal_3 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (((@Zlength Z) (((@replace_Znth Z) (((live_l * 201 ) + live_r )) (((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0) + 1 )) (cnt_values)))) = (201 * 201 ))
.

Definition max_words_entail_wit_15_2 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_cnt (201 * 201 ) ((@replace_Znth Z) (((live_l * 201 ) + live_r )) ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0)) (cnt_values)) )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
  **  ((( &( "v" ) )) # Int  |-> (Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0))
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (0 <= live_l) ”
  &&  “ (live_l < input_n) ”
  &&  “ (live_l <= (live_r + 1 )) ”
  &&  “ ((live_r + 1 ) <= input_n) ”
  &&  “ (IntervalRowProgress text_l words_l lengths_l ending_values_2 cnt_values_2 live_l (live_r + 1 ) ) ”
  &&  “ forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values_2) (0)) = 0)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
  **  ((( &( "v" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  TT && emp 
|--
  “ forall (row_index : Z), (((1 <= row_index) /\ (row_index <= ((@Zlength Z) (ending_values)))) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (((@replace_Znth Z) (((live_l * 201 ) + live_r )) ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0)) (cnt_values))) (0)) = 0)) ”
  &&  “ (IntervalRowProgress text_l words_l lengths_l ending_values ((@replace_Znth Z) (((live_l * 201 ) + live_r )) ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0)) (cnt_values)) live_l (live_r + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((live_l * 201 ) + live_r )) ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0)) (cnt_values)))) = (201 * 201 )) ”
  &&  emp
).

Definition max_words_entail_wit_15_2_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  forall (row_index : Z), (((1 <= row_index) /\ (row_index <= ((@Zlength Z) (ending_values)))) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (((@replace_Znth Z) (((live_l * 201 ) + live_r )) ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0)) (cnt_values))) (0)) = 0))
.

Definition max_words_entail_wit_15_2_split_goal_2 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntervalRowProgress text_l words_l lengths_l ending_values ((@replace_Znth Z) (((live_l * 201 ) + live_r )) ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0)) (cnt_values)) live_l (live_r + 1 ) )
.

Definition max_words_entail_wit_15_2_split_goal_3 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (((@Zlength Z) (((@replace_Znth Z) (((live_l * 201 ) + live_r )) ((Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0)) (cnt_values)))) = (201 * 201 ))
.

Definition max_words_entail_wit_16 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (0 <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH18 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "r" ) )) # Int  |-> live_r)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ ((-1) <= (live_l - 1 )) ”
  &&  “ ((live_l - 1 ) <= (input_n - 1 )) ”
  &&  “ (IntervalTableReady text_l words_l lengths_l ending_values_2 cnt_values_2 (live_l - 1 ) ) ”
  &&  “ forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values_2) (0)) = 0)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells_2 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
  **  ((( &( "r" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (0 <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH18 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  TT && emp 
|--
  “ (IntervalTableReady text_l words_l lengths_l ending_values cnt_values (live_l - 1 ) ) ”
  &&  emp
).

Definition max_words_entail_wit_16_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r >= input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (0 <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH18 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntervalTableReady text_l words_l lengths_l ending_values cnt_values (live_l - 1 ) )
.

Definition max_words_entail_wit_17 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_l < 0)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1 ))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l )) (PreH16 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  ((( &( "l" ) )) # Int  |-> live_l)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1) ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 201) ”
  &&  “ (DPZeroInit dp_cells_2 0 0 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
  **  ((( &( "l" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_l < 0)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1 ))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l )) (PreH16 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  TT && emp 
|--
  “ (DPZeroInit dp_cells 0 0 ) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) ) ”
  &&  emp
).

Definition max_words_entail_wit_17_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_l < 0)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1 ))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l )) (PreH16 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (DPZeroInit dp_cells 0 0 )
.

Definition max_words_entail_wit_17_split_goal_2 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_l < 0)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : ((-1) <= live_l)) (PreH14 : (live_l <= (input_n - 1 ))) (PreH15 : (IntervalTableReady text_l words_l lengths_l ending_values cnt_values live_l )) (PreH16 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )
.

Definition max_words_entail_wit_18 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_i < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i <= 201)) (PreH16 : (DPZeroInit dp_cells live_i 0 )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1) ) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < 201) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 41) ”
  &&  “ (DPZeroInit dp_cells_2 live_i 0 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
.

Definition max_words_entail_wit_19 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j >= 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  ((( &( "j" ) )) # Int  |-> live_j)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1) ) ”
  &&  “ (0 <= (live_i + 1 )) ”
  &&  “ ((live_i + 1 ) <= 201) ”
  &&  “ (DPZeroInit dp_cells_2 (live_i + 1 ) 0 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
  **  ((( &( "j" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j >= 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  TT && emp 
|--
  “ (DPZeroInit dp_cells (live_i + 1 ) 0 ) ”
  &&  emp
).

Definition max_words_entail_wit_19_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j >= 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  (DPZeroInit dp_cells (live_i + 1 ) 0 )
.

Definition max_words_entail_wit_20 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  (IntArray.mixed_full input_dp (201 * 41 ) ((@replace_Znth (@option Z)) (((live_i * 41 ) + live_j )) (((@Some Z) (0))) (dp_cells)) )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_cells_2: (@list (@option Z))) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1) ) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < 201) ”
  &&  “ (0 <= (live_j + 1 )) ”
  &&  “ ((live_j + 1 ) <= 41) ”
  &&  “ (DPZeroInit dp_cells_2 live_i (live_j + 1 ) ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells_2 )
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  TT && emp 
|--
  “ (DPZeroInit ((@replace_Znth (@option Z)) (((live_i * 41 ) + live_j )) (((@Some Z) (0))) (dp_cells)) live_i (live_j + 1 ) ) ”
  &&  emp
).

Definition max_words_entail_wit_20_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  (DPZeroInit ((@replace_Znth (@option Z)) (((live_i * 41 ) + live_j )) (((@Some Z) (0))) (dp_cells)) live_i (live_j + 1 ) )
.

Definition max_words_entail_wit_21 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_i >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i <= 201)) (PreH16 : (DPZeroInit dp_cells live_i 0 )),
  ((( &( "i" ) )) # Int  |-> live_i)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_values: (@list Z)) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values)) = (201 * 41 )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (input_k + 1 )) ”
  &&  “ (DPTableDone text_l words_l lengths_l dp_values 1 input_n ) ”
  &&  “ ((1 <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values 1 1 )) ”
  &&  “ (DPTableFutureZero dp_values input_n input_k 1 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  ((( &( "i" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_i >= 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i <= 201)) (PreH16 : (DPZeroInit dp_cells live_i 0 )),
  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  EX (ending_cells_2: (@list (@option Z)))  (dp_values: (@list Z)) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values)) = (201 * 41 )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (input_k + 1 )) ”
  &&  “ (DPTableDone text_l words_l lengths_l dp_values 1 input_n ) ”
  &&  “ ((1 <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values 1 1 )) ”
  &&  “ (DPTableFutureZero dp_values input_n input_k 1 ) ”
  &&  (IntArray.full input_dp (201 * 41 ) dp_values )
).

Definition max_words_entail_wit_22 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p <= input_k)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= (input_k + 1 ))) (PreH17 : (DPTableDone text_l words_l lengths_l dp_values live_p input_n )) (PreH18 : ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p ))) (PreH19 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_values_2: (@list Z)) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values_2)) = (201 * 41 )) ”
  &&  “ (1 <= live_p) ”
  &&  “ (live_p <= input_k) ”
  &&  “ (live_p <= live_p) ”
  &&  “ (live_p <= (input_n + 1 )) ”
  &&  “ (DPTablePrefix text_l words_l lengths_l dp_values_2 live_p live_p ) ”
  &&  “ (DPTableFutureZero dp_values_2 input_n input_k live_p ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.full input_dp (201 * 41 ) dp_values_2 )
.

Definition max_words_entail_wit_23 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p <> 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_values_2: (@list Z)) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values_2)) = (201 * 41 )) ”
  &&  “ (2 <= live_p) ”
  &&  “ (live_p <= input_k) ”
  &&  “ (live_p <= live_i) ”
  &&  “ (live_i <= input_n) ”
  &&  “ ((live_p - 1 ) <= (live_p - 1 )) ”
  &&  “ ((live_p - 1 ) <= live_i) ”
  &&  “ (DPTablePrefix text_l words_l lengths_l dp_values_2 live_p live_i ) ”
  &&  “ (DPTableFutureZero dp_values_2 input_n input_k live_p ) ”
  &&  “ (DPBestPrefix text_l words_l lengths_l ending_values_2 live_i live_p (live_p - 1 ) dp_values_2 0 ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.full input_dp (201 * 41 ) dp_values_2 )
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p <> 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  TT && emp 
|--
  “ (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p (live_p - 1 ) dp_values 0 ) ”
  &&  emp
).

Definition max_words_entail_wit_23_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p <> 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p (live_p - 1 ) dp_values 0 )
.

Definition max_words_entail_wit_24_1 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) > live_best)) (PreH2 : (live_q <= (live_i - 1 ))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1 ) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  ((( &( "v" ) )) # Int  |-> ((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ))
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_values_2: (@list Z)) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values_2)) = (201 * 41 )) ”
  &&  “ (2 <= live_p) ”
  &&  “ (live_p <= input_k) ”
  &&  “ (live_p <= live_i) ”
  &&  “ (live_i <= input_n) ”
  &&  “ ((live_p - 1 ) <= (live_q + 1 )) ”
  &&  “ ((live_q + 1 ) <= live_i) ”
  &&  “ (DPTablePrefix text_l words_l lengths_l dp_values_2 live_p live_i ) ”
  &&  “ (DPTableFutureZero dp_values_2 input_n input_k live_p ) ”
  &&  “ (DPBestPrefix text_l words_l lengths_l ending_values_2 live_i live_p (live_q + 1 ) dp_values_2 ((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.full input_dp (201 * 41 ) dp_values_2 )
  **  ((( &( "v" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) > live_best)) (PreH2 : (live_q <= (live_i - 1 ))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1 ) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  TT && emp 
|--
  “ (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p (live_q + 1 ) dp_values ((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) ) ”
  &&  emp
).

Definition max_words_entail_wit_24_1_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) > live_best)) (PreH2 : (live_q <= (live_i - 1 ))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1 ) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p (live_q + 1 ) dp_values ((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) )
.

Definition max_words_entail_wit_24_2 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) <= live_best)) (PreH2 : (live_q <= (live_i - 1 ))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1 ) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  ((( &( "v" ) )) # Int  |-> ((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ))
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_values_2: (@list Z)) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values_2)) = (201 * 41 )) ”
  &&  “ (2 <= live_p) ”
  &&  “ (live_p <= input_k) ”
  &&  “ (live_p <= live_i) ”
  &&  “ (live_i <= input_n) ”
  &&  “ ((live_p - 1 ) <= (live_q + 1 )) ”
  &&  “ ((live_q + 1 ) <= live_i) ”
  &&  “ (DPTablePrefix text_l words_l lengths_l dp_values_2 live_p live_i ) ”
  &&  “ (DPTableFutureZero dp_values_2 input_n input_k live_p ) ”
  &&  “ (DPBestPrefix text_l words_l lengths_l ending_values_2 live_i live_p (live_q + 1 ) dp_values_2 live_best ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.full input_dp (201 * 41 ) dp_values_2 )
  **  ((( &( "v" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) <= live_best)) (PreH2 : (live_q <= (live_i - 1 ))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1 ) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  TT && emp 
|--
  “ (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p (live_q + 1 ) dp_values live_best ) ”
  &&  emp
).

Definition max_words_entail_wit_24_2_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (((Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0) + (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0) ) <= live_best)) (PreH2 : (live_q <= (live_i - 1 ))) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (2 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= input_n)) (PreH20 : ((live_p - 1 ) <= live_q)) (PreH21 : (live_q <= live_i)) (PreH22 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH23 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH24 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p (live_q + 1 ) dp_values live_best )
.

Definition max_words_entail_wit_25_1 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (IntArray.full input_dp (201 * 41 ) ((@replace_Znth Z) (((live_i * 41 ) + live_p )) ((Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0)) (dp_values)) )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  ((( &( "best" ) )) # Int  |-> (Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0))
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_values_2: (@list Z)) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values_2)) = (201 * 41 )) ”
  &&  “ (1 <= live_p) ”
  &&  “ (live_p <= input_k) ”
  &&  “ (live_p <= (live_i + 1 )) ”
  &&  “ ((live_i + 1 ) <= (input_n + 1 )) ”
  &&  “ (DPTablePrefix text_l words_l lengths_l dp_values_2 live_p (live_i + 1 ) ) ”
  &&  “ (DPTableFutureZero dp_values_2 input_n input_k live_p ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.full input_dp (201 * 41 ) dp_values_2 )
  **  ((( &( "best" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  TT && emp 
|--
  “ (DPTableFutureZero ((@replace_Znth Z) (((live_i * 41 ) + 1 )) ((Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0)) (dp_values)) input_n input_k 1 ) ”
  &&  “ (DPTablePrefix text_l words_l lengths_l ((@replace_Znth Z) (((live_i * 41 ) + 1 )) ((Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0)) (dp_values)) 1 (live_i + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((live_i * 41 ) + 1 )) ((Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0)) (dp_values)))) = (201 * 41 )) ”
  &&  emp
).

Definition max_words_entail_wit_25_1_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (DPTableFutureZero ((@replace_Znth Z) (((live_i * 41 ) + 1 )) ((Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0)) (dp_values)) input_n input_k 1 )
.

Definition max_words_entail_wit_25_1_split_goal_2 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (DPTablePrefix text_l words_l lengths_l ((@replace_Znth Z) (((live_i * 41 ) + 1 )) ((Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0)) (dp_values)) 1 (live_i + 1 ) )
.

Definition max_words_entail_wit_25_1_split_goal_3 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (((@Zlength Z) (((@replace_Znth Z) (((live_i * 41 ) + 1 )) ((Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0)) (dp_values)))) = (201 * 41 ))
.

Definition max_words_entail_wit_25_2 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q > (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_dp (201 * 41 ) ((@replace_Znth Z) (((live_i * 41 ) + live_p )) (live_best) (dp_values)) )
  **  ((( &( "q" ) )) # Int  |-> live_q)
  **  ((( &( "best" ) )) # Int  |-> live_best)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_values_2: (@list Z)) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values_2)) = (201 * 41 )) ”
  &&  “ (1 <= live_p) ”
  &&  “ (live_p <= input_k) ”
  &&  “ (live_p <= (live_i + 1 )) ”
  &&  “ ((live_i + 1 ) <= (input_n + 1 )) ”
  &&  “ (DPTablePrefix text_l words_l lengths_l dp_values_2 live_p (live_i + 1 ) ) ”
  &&  “ (DPTableFutureZero dp_values_2 input_n input_k live_p ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.full input_dp (201 * 41 ) dp_values_2 )
  **  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q > (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  TT && emp 
|--
  “ (DPTableFutureZero ((@replace_Znth Z) (((live_i * 41 ) + live_p )) (live_best) (dp_values)) input_n input_k live_p ) ”
  &&  “ (DPTablePrefix text_l words_l lengths_l ((@replace_Znth Z) (((live_i * 41 ) + live_p )) (live_best) (dp_values)) live_p (live_i + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((live_i * 41 ) + live_p )) (live_best) (dp_values)))) = (201 * 41 )) ”
  &&  emp
).

Definition max_words_entail_wit_25_2_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q > (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (DPTableFutureZero ((@replace_Znth Z) (((live_i * 41 ) + live_p )) (live_best) (dp_values)) input_n input_k live_p )
.

Definition max_words_entail_wit_25_2_split_goal_2 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q > (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (DPTablePrefix text_l words_l lengths_l ((@replace_Znth Z) (((live_i * 41 ) + live_p )) (live_best) (dp_values)) live_p (live_i + 1 ) )
.

Definition max_words_entail_wit_25_2_split_goal_3 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q > (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (((@Zlength Z) (((@replace_Znth Z) (((live_i * 41 ) + live_p )) (live_best) (dp_values)))) = (201 * 41 ))
.

Definition max_words_entail_wit_26 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_i > input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1 ))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p )),
  ((( &( "i" ) )) # Int  |-> live_i)
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_values_2: (@list Z))  (dp_values_2: (@list Z)) ,
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values_2 cnt_values_2 (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values_2)) = (201 * 41 )) ”
  &&  “ (1 <= (live_p + 1 )) ”
  &&  “ ((live_p + 1 ) <= (input_k + 1 )) ”
  &&  “ (DPTableDone text_l words_l lengths_l dp_values_2 (live_p + 1 ) input_n ) ”
  &&  “ (((live_p + 1 ) <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values_2 (live_p + 1 ) (live_p + 1 ) )) ”
  &&  “ (DPTableFutureZero dp_values_2 input_n input_k (live_p + 1 ) ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values_2 )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values_2 )
  **  (IntArray.full input_dp (201 * 41 ) dp_values_2 )
  **  ((( &( "i" ) )) # Int  |->_)
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_i > input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1 ))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p )),
  TT && emp 
|--
  “ (DPTableFutureZero dp_values input_n input_k (live_p + 1 ) ) ”
  &&  “ (((live_p + 1 ) <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values (live_p + 1 ) (live_p + 1 ) )) ”
  &&  “ (DPTableDone text_l words_l lengths_l dp_values (live_p + 1 ) input_n ) ”
  &&  emp
).

Definition max_words_entail_wit_26_split_goal_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_i > input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1 ))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (DPTableFutureZero dp_values input_n input_k (live_p + 1 ) )
.

Definition max_words_entail_wit_26_split_goal_2 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_i > input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1 ))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (((live_p + 1 ) <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values (live_p + 1 ) (live_p + 1 ) ))
.

Definition max_words_entail_wit_26_split_goal_3 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_i > input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= (input_n + 1 ))) (PreH19 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH20 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (DPTableDone text_l words_l lengths_l dp_values (live_p + 1 ) input_n )
.

Definition max_words_return_wit_1 :=
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p > input_k)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= (input_k + 1 ))) (PreH17 : (DPTableDone text_l words_l lengths_l dp_values live_p input_n )) (PreH18 : ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p ))) (PreH19 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_cells: (@list (@option Z)))  (cnt_values_2: (@list Z))  (dp_cells: (@list (@option Z)))  (dp_values_2: (@list Z)) ,
  “ (MaximumWordCount input_n input_k input_s text_l words_l lengths_l (Znth ((input_n * 41 ) + input_k ) dp_values 0) ) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (TableCells cnt_cells cnt_values_2 ) ”
  &&  “ (((@Zlength Z) (dp_values_2)) = (201 * 41 )) ”
  &&  “ (DPCells dp_cells dp_values_2 (input_n + 1 ) (input_k + 1 ) ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells_2 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
) \/
(
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p > input_k)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= (input_k + 1 ))) (PreH17 : (DPTableDone text_l words_l lengths_l dp_values live_p input_n )) (PreH18 : ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p ))) (PreH19 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
|--
  EX (ending_cells_2: (@list (@option Z)))  (ending_values_2: (@list Z))  (cnt_cells: (@list (@option Z)))  (cnt_values_2: (@list Z))  (dp_cells: (@list (@option Z)))  (dp_values_2: (@list Z)) ,
  “ (MaximumWordCount input_n input_k input_s text_l words_l lengths_l (Znth ((input_n * 41 ) + input_k ) dp_values 0) ) ”
  &&  “ (((@Zlength Z) (ending_values_2)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values_2 ) ”
  &&  “ (MixedPrefixCells ending_cells_2 ending_values_2 input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values_2)) = (201 * 201 )) ”
  &&  “ (TableCells cnt_cells cnt_values_2 ) ”
  &&  “ (((@Zlength Z) (dp_values_2)) = (201 * 41 )) ”
  &&  “ (DPCells dp_cells dp_values_2 (input_n + 1 ) (input_k + 1 ) ) ”
  &&  (IntArray.mixed_full input_ending 200 ending_cells_2 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
).

Definition max_words_partial_solve_wit_1 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_i < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i <= input_n)) (PreH11 : (((@Zlength Z) (ending_values)) = live_i)) (PreH12 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH13 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH14 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )) (PreH15 : (MixedPrefixCells ending_cells ending_values live_i )) (PreH16 : (EarliestEndPrefix text_l words_l lengths_l ending_values live_i )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  “ (live_i < input_n) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values live_i ) ”
  &&  “ (EarliestEndPrefix text_l words_l lengths_l ending_values live_i ) ”
  &&  (((input_ending + (live_i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
.

Definition max_words_partial_solve_wit_2 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_w < input_s)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (0 <= live_i)) (PreH10 : (live_i < input_n)) (PreH11 : (0 <= live_w)) (PreH12 : (live_w <= input_s)) (PreH13 : (((@Zlength Z) (ending_values)) = live_i)) (PreH14 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH15 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH16 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH17 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH18 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  “ (live_w < input_s) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= live_w) ”
  &&  “ (live_w <= input_s) ”
  &&  “ (((@Zlength Z) (ending_values)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  (((input_lengths + (live_w * sizeof(INT)))) # Int  |-> (Znth live_w lengths_l 0))
  **  (IntArray.missing_i input_lengths live_w 0 input_s lengths_l )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
.

Definition max_words_partial_solve_wit_3 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (0 <= live_i)) (PreH9 : (live_i < input_n)) (PreH10 : (0 <= live_w)) (PreH11 : (live_w < input_s)) (PreH12 : (((@Zlength Z) (ending_values)) = live_i)) (PreH13 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH14 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH15 : (1 <= live_len)) (PreH16 : (live_len <= (input_n - live_i ))) (PreH17 : (live_ok = 1)) (PreH18 : (0 <= live_j)) (PreH19 : (live_j < live_len)) (PreH20 : (0 <= (live_i + live_j ))) (PreH21 : ((live_i + live_j ) < input_n)) (PreH22 : (0 <= ((live_w * 201 ) + live_j ))) (PreH23 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= live_w) ”
  &&  “ (live_w < input_s) ”
  &&  “ (((@Zlength Z) (ending_values)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (live_len = ((@Znth Z) (live_w) (lengths_l) (0))) ”
  &&  “ (1 <= live_len) ”
  &&  “ (live_len <= (input_n - live_i )) ”
  &&  “ (live_ok = 1) ”
  &&  “ (0 <= live_j) ”
  &&  “ (live_j < live_len) ”
  &&  “ (0 <= (live_i + live_j )) ”
  &&  “ ((live_i + live_j ) < input_n) ”
  &&  “ (0 <= ((live_w * 201 ) + live_j )) ”
  &&  “ (((live_w * 201 ) + live_j ) < (201 * input_s )) ”
  &&  “ (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value ) ”
  &&  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  (((input_text + ((live_i + live_j ) * sizeof(INT)))) # Int  |-> (Znth (live_i + live_j ) text_l 0))
  **  (IntArray.missing_i input_text (live_i + live_j ) 0 input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (((input_ending + (live_i * sizeof(INT)))) # Int  |-> current_value)
  **  (IntArray.mixed_missing_i input_ending live_i 0 200 ending_cells )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
.

Definition max_words_partial_solve_wit_4 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_w: Z) (live_j: Z) (live_len: Z) (live_ok: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (current_value: Z) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (2 <= input_k)) (PreH2 : (input_k <= 40)) (PreH3 : (1 <= input_s)) (PreH4 : (input_s <= 6)) (PreH5 : (1 <= input_n)) (PreH6 : (input_n <= 200)) (PreH7 : (input_k <= input_n)) (PreH8 : (0 <= live_i)) (PreH9 : (live_i < input_n)) (PreH10 : (0 <= live_w)) (PreH11 : (live_w < input_s)) (PreH12 : (((@Zlength Z) (ending_values)) = live_i)) (PreH13 : forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)))) (PreH14 : (live_len = ((@Znth Z) (live_w) (lengths_l) (0)))) (PreH15 : (1 <= live_len)) (PreH16 : (live_len <= (input_n - live_i ))) (PreH17 : (live_ok = 1)) (PreH18 : (0 <= live_j)) (PreH19 : (live_j < live_len)) (PreH20 : (0 <= (live_i + live_j ))) (PreH21 : ((live_i + live_j ) < input_n)) (PreH22 : (0 <= ((live_w * 201 ) + live_j ))) (PreH23 : (((live_w * 201 ) + live_j ) < (201 * input_s ))) (PreH24 : (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) )) (PreH25 : (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value)))) (PreH26 : (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value )) (PreH27 : (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j )) (PreH28 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells )) (PreH29 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < input_n) ”
  &&  “ (0 <= live_w) ”
  &&  “ (live_w < input_s) ”
  &&  “ (((@Zlength Z) (ending_values)) = live_i) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> ((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201))) ”
  &&  “ (live_len = ((@Znth Z) (live_w) (lengths_l) (0))) ”
  &&  “ (1 <= live_len) ”
  &&  “ (live_len <= (input_n - live_i )) ”
  &&  “ (live_ok = 1) ”
  &&  “ (0 <= live_j) ”
  &&  “ (live_j < live_len) ”
  &&  “ (0 <= (live_i + live_j )) ”
  &&  “ ((live_i + live_j ) < input_n) ”
  &&  “ (0 <= ((live_w * 201 ) + live_j )) ”
  &&  “ (((live_w * 201 ) + live_j ) < (201 * input_s )) ”
  &&  “ (MixedPrefixCells ending_cells ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) (live_i + 1 ) ) ”
  &&  “ (((@Znth (@option Z)) (live_i) (ending_cells) ((@None Z))) = ((@Some Z) (current_value))) ”
  &&  “ (EarliestEndScan text_l words_l lengths_l ((@app Z) (ending_values) (((@cons Z) (current_value) ((@nil Z))))) live_i live_w current_value ) ”
  &&  “ (PrefixMatchChecked text_l words_l lengths_l live_i live_w live_j ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) cnt_cells ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  (((input_words + (((live_w * 201 ) + live_j ) * sizeof(INT)))) # Int  |-> (Znth ((live_w * 201 ) + live_j ) words_l 0))
  **  (IntArray.missing_i input_words ((live_w * 201 ) + live_j ) 0 (201 * input_s ) words_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
.

Definition max_words_partial_solve_wit_5 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_cells: (@list (@option Z))) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < 201)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (0 <= live_l)) (PreH13 : (live_l < 201)) (PreH14 : (0 <= live_r)) (PreH15 : (live_r <= 201)) (PreH16 : (CountZeroInit cnt_cells live_l live_r )) (PreH17 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_cnt (201 * 201 ) cnt_cells )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  “ (live_r < 201) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values input_n ) ”
  &&  “ (0 <= live_l) ”
  &&  “ (live_l < 201) ”
  &&  “ (0 <= live_r) ”
  &&  “ (live_r <= 201) ”
  &&  “ (CountZeroInit cnt_cells live_l live_r ) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  (((input_cnt + (((live_l * 201 ) + live_r ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i input_cnt ((live_l * 201 ) + live_r ) 0 (201 * 201 ) cnt_cells )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
.

Definition max_words_partial_solve_wit_6 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (0 <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH18 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  “ (live_r < input_n) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values)) = (201 * 201 )) ”
  &&  “ (0 <= live_l) ”
  &&  “ (live_l < input_n) ”
  &&  “ (live_l <= live_r) ”
  &&  “ (live_r <= input_n) ”
  &&  “ (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r ) ”
  &&  “ forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  (((input_cnt + ((((live_l + 1 ) * 201 ) + live_r ) * sizeof(INT)))) # Int  |-> (Znth (((live_l + 1 ) * 201 ) + live_r ) cnt_values 0))
  **  (IntArray.missing_i input_cnt (((live_l + 1 ) * 201 ) + live_r ) 0 (201 * 201 ) cnt_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
.

Definition max_words_partial_solve_wit_7 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_r < input_n)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (0 <= live_l)) (PreH14 : (live_l < input_n)) (PreH15 : (live_l <= live_r)) (PreH16 : (live_r <= input_n)) (PreH17 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH18 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH19 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  “ (live_r < input_n) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values)) = (201 * 201 )) ”
  &&  “ (0 <= live_l) ”
  &&  “ (live_l < input_n) ”
  &&  “ (live_l <= live_r) ”
  &&  “ (live_r <= input_n) ”
  &&  “ (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r ) ”
  &&  “ forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  (((input_ending + (live_l * sizeof(INT)))) # Int  |-> (Znth (live_l - 0 ) ending_values 0))
  **  (IntArray.missing_i input_ending live_l 0 input_n ending_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
.

Definition max_words_partial_solve_wit_8 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) <= live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  “ ((Znth (live_l - 0 ) ending_values 0) <= live_r) ”
  &&  “ (live_r < input_n) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values)) = (201 * 201 )) ”
  &&  “ (0 <= live_l) ”
  &&  “ (live_l < input_n) ”
  &&  “ (live_l <= live_r) ”
  &&  “ (live_r <= input_n) ”
  &&  “ (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r ) ”
  &&  “ forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  (((input_cnt + (((live_l * 201 ) + live_r ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i input_cnt ((live_l * 201 ) + live_r ) 0 (201 * 201 ) cnt_values )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
.

Definition max_words_partial_solve_wit_9 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_l: Z) (live_r: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : ((Znth (live_l - 0 ) ending_values 0) > live_r)) (PreH2 : (live_r < input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (0 <= live_l)) (PreH15 : (live_l < input_n)) (PreH16 : (live_l <= live_r)) (PreH17 : (live_r <= input_n)) (PreH18 : (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r )) (PreH19 : forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0))) (PreH20 : ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells )),
  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  “ ((Znth (live_l - 0 ) ending_values 0) > live_r) ”
  &&  “ (live_r < input_n) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values)) = (201 * 201 )) ”
  &&  “ (0 <= live_l) ”
  &&  “ (live_l < input_n) ”
  &&  “ (live_l <= live_r) ”
  &&  “ (live_r <= input_n) ”
  &&  “ (IntervalRowProgress text_l words_l lengths_l ending_values cnt_values live_l live_r ) ”
  &&  “ forall (row_index : Z), (((1 <= row_index) /\ (row_index <= input_n)) -> (((@Znth Z) ((((row_index * 201 ) + row_index ) - 1 )) (cnt_values) (0)) = 0)) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) dp_cells ) ”
  &&  (((input_cnt + (((live_l * 201 ) + live_r ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i input_cnt ((live_l * 201 ) + live_r ) 0 (201 * 201 ) cnt_values )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
.

Definition max_words_partial_solve_wit_10 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_j: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_cells: (@list (@option Z)))  (PreH1 : (live_j < 41)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (0 <= live_i)) (PreH15 : (live_i < 201)) (PreH16 : (0 <= live_j)) (PreH17 : (live_j <= 41)) (PreH18 : (DPZeroInit dp_cells live_i live_j )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.mixed_full input_dp (201 * 41 ) dp_cells )
|--
  “ (live_j < 41) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) ) ”
  &&  “ (0 <= live_i) ”
  &&  “ (live_i < 201) ”
  &&  “ (0 <= live_j) ”
  &&  “ (live_j <= 41) ”
  &&  “ (DPZeroInit dp_cells live_i live_j ) ”
  &&  (((input_dp + (((live_i * 41 ) + live_j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i input_dp ((live_i * 41 ) + live_j ) 0 (201 * 41 ) dp_cells )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
.

Definition max_words_partial_solve_wit_11 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
|--
  “ (live_p = 1) ”
  &&  “ (live_i <= input_n) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values)) = (201 * 41 )) ”
  &&  “ (1 <= live_p) ”
  &&  “ (live_p <= input_k) ”
  &&  “ (live_p <= live_i) ”
  &&  “ (live_i <= (input_n + 1 )) ”
  &&  “ (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i ) ”
  &&  “ (DPTableFutureZero dp_values input_n input_k live_p ) ”
  &&  (((input_cnt + ((((0 * 201 ) + live_i ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth (((0 * 201 ) + live_i ) - 1 ) cnt_values 0))
  **  (IntArray.missing_i input_cnt (((0 * 201 ) + live_i ) - 1 ) 0 (201 * 201 ) cnt_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
.

Definition max_words_partial_solve_wit_12 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
|--
  “ (live_q <= (live_i - 1 )) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values)) = (201 * 41 )) ”
  &&  “ (2 <= live_p) ”
  &&  “ (live_p <= input_k) ”
  &&  “ (live_p <= live_i) ”
  &&  “ (live_i <= input_n) ”
  &&  “ ((live_p - 1 ) <= live_q) ”
  &&  “ (live_q <= live_i) ”
  &&  “ (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i ) ”
  &&  “ (DPTableFutureZero dp_values input_n input_k live_p ) ”
  &&  “ (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best ) ”
  &&  (((input_dp + ((((live_q * 41 ) + live_p ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth (((live_q * 41 ) + live_p ) - 1 ) dp_values 0))
  **  (IntArray.missing_i input_dp (((live_q * 41 ) + live_p ) - 1 ) 0 (201 * 41 ) dp_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
.

Definition max_words_partial_solve_wit_13 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q <= (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
|--
  “ (live_q <= (live_i - 1 )) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values)) = (201 * 41 )) ”
  &&  “ (2 <= live_p) ”
  &&  “ (live_p <= input_k) ”
  &&  “ (live_p <= live_i) ”
  &&  “ (live_i <= input_n) ”
  &&  “ ((live_p - 1 ) <= live_q) ”
  &&  “ (live_q <= live_i) ”
  &&  “ (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i ) ”
  &&  “ (DPTableFutureZero dp_values input_n input_k live_p ) ”
  &&  “ (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best ) ”
  &&  (((input_cnt + ((((live_q * 201 ) + live_i ) - 1 ) * sizeof(INT)))) # Int  |-> (Znth (((live_q * 201 ) + live_i ) - 1 ) cnt_values 0))
  **  (IntArray.missing_i input_cnt (((live_q * 201 ) + live_i ) - 1 ) 0 (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
.

Definition max_words_partial_solve_wit_14 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p = 1)) (PreH2 : (live_i <= input_n)) (PreH3 : (2 <= input_k)) (PreH4 : (input_k <= 40)) (PreH5 : (1 <= input_s)) (PreH6 : (input_s <= 6)) (PreH7 : (1 <= input_n)) (PreH8 : (input_n <= 200)) (PreH9 : (input_k <= input_n)) (PreH10 : (((@Zlength Z) (ending_values)) = input_n)) (PreH11 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH12 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH13 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH14 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH15 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH16 : (1 <= live_p)) (PreH17 : (live_p <= input_k)) (PreH18 : (live_p <= live_i)) (PreH19 : (live_i <= (input_n + 1 ))) (PreH20 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH21 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
|--
  “ (live_p = 1) ”
  &&  “ (live_i <= input_n) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values)) = (201 * 41 )) ”
  &&  “ (1 <= live_p) ”
  &&  “ (live_p <= input_k) ”
  &&  “ (live_p <= live_i) ”
  &&  “ (live_i <= (input_n + 1 )) ”
  &&  “ (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i ) ”
  &&  “ (DPTableFutureZero dp_values input_n input_k live_p ) ”
  &&  (((input_dp + (((live_i * 41 ) + live_p ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i input_dp ((live_i * 41 ) + live_p ) 0 (201 * 41 ) dp_values )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
.

Definition max_words_partial_solve_wit_15 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_i: Z) (live_p: Z) (live_q: Z) (live_best: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_q > (live_i - 1 ))) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (2 <= live_p)) (PreH16 : (live_p <= input_k)) (PreH17 : (live_p <= live_i)) (PreH18 : (live_i <= input_n)) (PreH19 : ((live_p - 1 ) <= live_q)) (PreH20 : (live_q <= live_i)) (PreH21 : (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i )) (PreH22 : (DPTableFutureZero dp_values input_n input_k live_p )) (PreH23 : (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
|--
  “ (live_q > (live_i - 1 )) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values)) = (201 * 41 )) ”
  &&  “ (2 <= live_p) ”
  &&  “ (live_p <= input_k) ”
  &&  “ (live_p <= live_i) ”
  &&  “ (live_i <= input_n) ”
  &&  “ ((live_p - 1 ) <= live_q) ”
  &&  “ (live_q <= live_i) ”
  &&  “ (DPTablePrefix text_l words_l lengths_l dp_values live_p live_i ) ”
  &&  “ (DPTableFutureZero dp_values input_n input_k live_p ) ”
  &&  “ (DPBestPrefix text_l words_l lengths_l ending_values live_i live_p live_q dp_values live_best ) ”
  &&  (((input_dp + (((live_i * 41 ) + live_p ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i input_dp ((live_i * 41 ) + live_p ) 0 (201 * 41 ) dp_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
.

Definition max_words_partial_solve_wit_16 :=
forall (input_n: Z) (input_k: Z) (input_s: Z) (input_text: Z) (input_words: Z) (input_lengths: Z) (input_ending: Z) (input_cnt: Z) (input_dp: Z) (text_l: (@list Z)) (words_l: (@list Z)) (lengths_l: (@list Z)) (live_p: Z) (ending_cells: (@list (@option Z))) (ending_values: (@list Z)) (cnt_values: (@list Z)) (dp_values: (@list Z))  (PreH1 : (live_p > input_k)) (PreH2 : (2 <= input_k)) (PreH3 : (input_k <= 40)) (PreH4 : (1 <= input_s)) (PreH5 : (input_s <= 6)) (PreH6 : (1 <= input_n)) (PreH7 : (input_n <= 200)) (PreH8 : (input_k <= input_n)) (PreH9 : (((@Zlength Z) (ending_values)) = input_n)) (PreH10 : (EarliestEnd text_l words_l lengths_l ending_values )) (PreH11 : (MixedPrefixCells ending_cells ending_values input_n )) (PreH12 : (((@Zlength Z) (cnt_values)) = (201 * 201 ))) (PreH13 : (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) )) (PreH14 : (((@Zlength Z) (dp_values)) = (201 * 41 ))) (PreH15 : (1 <= live_p)) (PreH16 : (live_p <= (input_k + 1 ))) (PreH17 : (DPTableDone text_l words_l lengths_l dp_values live_p input_n )) (PreH18 : ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p ))) (PreH19 : (DPTableFutureZero dp_values input_n input_k live_p )),
  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
  **  (IntArray.full input_dp (201 * 41 ) dp_values )
|--
  “ (live_p > input_k) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l words_l lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values input_n ) ”
  &&  “ (((@Zlength Z) (cnt_values)) = (201 * 201 )) ”
  &&  “ (IntervalTableDone text_l words_l lengths_l ending_values cnt_values (-1) ) ”
  &&  “ (((@Zlength Z) (dp_values)) = (201 * 41 )) ”
  &&  “ (1 <= live_p) ”
  &&  “ (live_p <= (input_k + 1 )) ”
  &&  “ (DPTableDone text_l words_l lengths_l dp_values live_p input_n ) ”
  &&  “ ((live_p <= input_k) -> (DPTablePrefix text_l words_l lengths_l dp_values live_p live_p )) ”
  &&  “ (DPTableFutureZero dp_values input_n input_k live_p ) ”
  &&  (((input_dp + (((input_n * 41 ) + input_k ) * sizeof(INT)))) # Int  |-> (Znth ((input_n * 41 ) + input_k ) dp_values 0))
  **  (IntArray.missing_i input_dp ((input_n * 41 ) + input_k ) 0 (201 * 41 ) dp_values )
  **  (IntArray.full input_text input_n text_l )
  **  (IntArray.full input_words (201 * input_s ) words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.seg input_ending 0 input_n ending_values )
  **  (IntArray.undef_seg input_ending input_n 200 )
  **  (IntArray.full input_cnt (201 * 201 ) cnt_values )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include undef_int_array_Strategy_Correct.
Include mixed_int_array_Strategy_Correct.

Axiom proof_of_max_words_safety_wit_1 : max_words_safety_wit_1.
Axiom proof_of_max_words_safety_wit_2 : max_words_safety_wit_2.
Axiom proof_of_max_words_safety_wit_3 : max_words_safety_wit_3.
Axiom proof_of_max_words_safety_wit_4 : max_words_safety_wit_4.
Axiom proof_of_max_words_safety_wit_5 : max_words_safety_wit_5.
Axiom proof_of_max_words_safety_wit_6 : max_words_safety_wit_6.
Axiom proof_of_max_words_safety_wit_7 : max_words_safety_wit_7.
Axiom proof_of_max_words_safety_wit_8 : max_words_safety_wit_8.
Axiom proof_of_max_words_safety_wit_9 : max_words_safety_wit_9.
Axiom proof_of_max_words_safety_wit_10 : max_words_safety_wit_10.
Axiom proof_of_max_words_safety_wit_11 : max_words_safety_wit_11.
Axiom proof_of_max_words_safety_wit_12 : max_words_safety_wit_12.
Axiom proof_of_max_words_safety_wit_13 : max_words_safety_wit_13.
Axiom proof_of_max_words_safety_wit_14 : max_words_safety_wit_14.
Axiom proof_of_max_words_safety_wit_15 : max_words_safety_wit_15.
Axiom proof_of_max_words_safety_wit_16 : max_words_safety_wit_16.
Axiom proof_of_max_words_safety_wit_17 : max_words_safety_wit_17.
Axiom proof_of_max_words_safety_wit_18 : max_words_safety_wit_18.
Axiom proof_of_max_words_safety_wit_19 : max_words_safety_wit_19.
Axiom proof_of_max_words_safety_wit_20 : max_words_safety_wit_20.
Axiom proof_of_max_words_safety_wit_21 : max_words_safety_wit_21.
Axiom proof_of_max_words_safety_wit_22 : max_words_safety_wit_22.
Axiom proof_of_max_words_safety_wit_23 : max_words_safety_wit_23.
Axiom proof_of_max_words_safety_wit_24 : max_words_safety_wit_24.
Axiom proof_of_max_words_safety_wit_25 : max_words_safety_wit_25.
Axiom proof_of_max_words_safety_wit_26 : max_words_safety_wit_26.
Axiom proof_of_max_words_safety_wit_27 : max_words_safety_wit_27.
Axiom proof_of_max_words_safety_wit_28 : max_words_safety_wit_28.
Axiom proof_of_max_words_safety_wit_29 : max_words_safety_wit_29.
Axiom proof_of_max_words_safety_wit_30 : max_words_safety_wit_30.
Axiom proof_of_max_words_safety_wit_31 : max_words_safety_wit_31.
Axiom proof_of_max_words_safety_wit_32 : max_words_safety_wit_32.
Axiom proof_of_max_words_safety_wit_33 : max_words_safety_wit_33.
Axiom proof_of_max_words_safety_wit_34 : max_words_safety_wit_34.
Axiom proof_of_max_words_safety_wit_35 : max_words_safety_wit_35.
Axiom proof_of_max_words_safety_wit_36 : max_words_safety_wit_36.
Axiom proof_of_max_words_safety_wit_37 : max_words_safety_wit_37.
Axiom proof_of_max_words_safety_wit_38 : max_words_safety_wit_38.
Axiom proof_of_max_words_safety_wit_39 : max_words_safety_wit_39.
Axiom proof_of_max_words_safety_wit_40 : max_words_safety_wit_40.
Axiom proof_of_max_words_safety_wit_41 : max_words_safety_wit_41.
Axiom proof_of_max_words_safety_wit_42 : max_words_safety_wit_42.
Axiom proof_of_max_words_safety_wit_43 : max_words_safety_wit_43.
Axiom proof_of_max_words_safety_wit_44 : max_words_safety_wit_44.
Axiom proof_of_max_words_safety_wit_45 : max_words_safety_wit_45.
Axiom proof_of_max_words_safety_wit_46 : max_words_safety_wit_46.
Axiom proof_of_max_words_safety_wit_47 : max_words_safety_wit_47.
Axiom proof_of_max_words_safety_wit_48 : max_words_safety_wit_48.
Axiom proof_of_max_words_safety_wit_49 : max_words_safety_wit_49.
Axiom proof_of_max_words_safety_wit_50 : max_words_safety_wit_50.
Axiom proof_of_max_words_safety_wit_51 : max_words_safety_wit_51.
Axiom proof_of_max_words_safety_wit_52 : max_words_safety_wit_52.
Axiom proof_of_max_words_safety_wit_53 : max_words_safety_wit_53.
Axiom proof_of_max_words_safety_wit_54 : max_words_safety_wit_54.
Axiom proof_of_max_words_safety_wit_55 : max_words_safety_wit_55.
Axiom proof_of_max_words_safety_wit_56 : max_words_safety_wit_56.
Axiom proof_of_max_words_safety_wit_57 : max_words_safety_wit_57.
Axiom proof_of_max_words_safety_wit_58 : max_words_safety_wit_58.
Axiom proof_of_max_words_safety_wit_59 : max_words_safety_wit_59.
Axiom proof_of_max_words_safety_wit_60 : max_words_safety_wit_60.
Axiom proof_of_max_words_safety_wit_61 : max_words_safety_wit_61.
Axiom proof_of_max_words_safety_wit_62 : max_words_safety_wit_62.
Axiom proof_of_max_words_safety_wit_63 : max_words_safety_wit_63.
Axiom proof_of_max_words_safety_wit_64 : max_words_safety_wit_64.
Axiom proof_of_max_words_safety_wit_65 : max_words_safety_wit_65.
Axiom proof_of_max_words_safety_wit_66 : max_words_safety_wit_66.
Axiom proof_of_max_words_safety_wit_67 : max_words_safety_wit_67.
Axiom proof_of_max_words_safety_wit_68 : max_words_safety_wit_68.
Axiom proof_of_max_words_safety_wit_69 : max_words_safety_wit_69.
Axiom proof_of_max_words_safety_wit_70 : max_words_safety_wit_70.
Axiom proof_of_max_words_safety_wit_71 : max_words_safety_wit_71.
Axiom proof_of_max_words_safety_wit_72 : max_words_safety_wit_72.
Axiom proof_of_max_words_safety_wit_73 : max_words_safety_wit_73.
Axiom proof_of_max_words_safety_wit_74 : max_words_safety_wit_74.
Axiom proof_of_max_words_safety_wit_75 : max_words_safety_wit_75.
Axiom proof_of_max_words_safety_wit_76 : max_words_safety_wit_76.
Axiom proof_of_max_words_safety_wit_77 : max_words_safety_wit_77.
Axiom proof_of_max_words_safety_wit_78 : max_words_safety_wit_78.
Axiom proof_of_max_words_safety_wit_79 : max_words_safety_wit_79.
Axiom proof_of_max_words_safety_wit_80 : max_words_safety_wit_80.
Axiom proof_of_max_words_safety_wit_81 : max_words_safety_wit_81.
Axiom proof_of_max_words_safety_wit_82 : max_words_safety_wit_82.
Axiom proof_of_max_words_safety_wit_83 : max_words_safety_wit_83.
Axiom proof_of_max_words_safety_wit_84 : max_words_safety_wit_84.
Axiom proof_of_max_words_safety_wit_85 : max_words_safety_wit_85.
Axiom proof_of_max_words_safety_wit_86 : max_words_safety_wit_86.
Axiom proof_of_max_words_safety_wit_87 : max_words_safety_wit_87.
Axiom proof_of_max_words_safety_wit_88 : max_words_safety_wit_88.
Axiom proof_of_max_words_safety_wit_89 : max_words_safety_wit_89.
Axiom proof_of_max_words_safety_wit_90 : max_words_safety_wit_90.
Axiom proof_of_max_words_safety_wit_91 : max_words_safety_wit_91.
Axiom proof_of_max_words_safety_wit_92 : max_words_safety_wit_92.
Axiom proof_of_max_words_safety_wit_93 : max_words_safety_wit_93.
Axiom proof_of_max_words_safety_wit_94 : max_words_safety_wit_94.
Axiom proof_of_max_words_safety_wit_95 : max_words_safety_wit_95.
Axiom proof_of_max_words_safety_wit_96 : max_words_safety_wit_96.
Axiom proof_of_max_words_safety_wit_97 : max_words_safety_wit_97.
Axiom proof_of_max_words_safety_wit_98 : max_words_safety_wit_98.
Axiom proof_of_max_words_safety_wit_99 : max_words_safety_wit_99.
Axiom proof_of_max_words_safety_wit_100 : max_words_safety_wit_100.
Axiom proof_of_max_words_safety_wit_101 : max_words_safety_wit_101.
Axiom proof_of_max_words_safety_wit_102 : max_words_safety_wit_102.
Axiom proof_of_max_words_safety_wit_103 : max_words_safety_wit_103.
Axiom proof_of_max_words_safety_wit_104 : max_words_safety_wit_104.
Axiom proof_of_max_words_safety_wit_105 : max_words_safety_wit_105.
Axiom proof_of_max_words_safety_wit_106 : max_words_safety_wit_106.
Axiom proof_of_max_words_safety_wit_107 : max_words_safety_wit_107.
Axiom proof_of_max_words_safety_wit_108 : max_words_safety_wit_108.
Axiom proof_of_max_words_safety_wit_109 : max_words_safety_wit_109.
Axiom proof_of_max_words_safety_wit_110 : max_words_safety_wit_110.
Axiom proof_of_max_words_safety_wit_111 : max_words_safety_wit_111.
Axiom proof_of_max_words_safety_wit_112 : max_words_safety_wit_112.
Axiom proof_of_max_words_safety_wit_113 : max_words_safety_wit_113.
Axiom proof_of_max_words_safety_wit_114 : max_words_safety_wit_114.
Axiom proof_of_max_words_safety_wit_115 : max_words_safety_wit_115.
Axiom proof_of_max_words_safety_wit_116 : max_words_safety_wit_116.
Axiom proof_of_max_words_safety_wit_117 : max_words_safety_wit_117.
Axiom proof_of_max_words_safety_wit_118 : max_words_safety_wit_118.
Axiom proof_of_max_words_safety_wit_119 : max_words_safety_wit_119.
Axiom proof_of_max_words_safety_wit_120 : max_words_safety_wit_120.
Axiom proof_of_max_words_safety_wit_121 : max_words_safety_wit_121.
Axiom proof_of_max_words_entail_wit_1 : max_words_entail_wit_1.
Axiom proof_of_max_words_entail_wit_2 : max_words_entail_wit_2.
Axiom proof_of_max_words_entail_wit_3 : max_words_entail_wit_3.
Axiom proof_of_max_words_entail_wit_4 : max_words_entail_wit_4.
Axiom proof_of_max_words_entail_wit_5 : max_words_entail_wit_5.
Axiom proof_of_max_words_entail_wit_6_1 : max_words_entail_wit_6_1.
Axiom proof_of_max_words_entail_wit_6_2 : max_words_entail_wit_6_2.
Axiom proof_of_max_words_entail_wit_6_3 : max_words_entail_wit_6_3.
Axiom proof_of_max_words_entail_wit_7_1 : max_words_entail_wit_7_1.
Axiom proof_of_max_words_entail_wit_7_2 : max_words_entail_wit_7_2.
Axiom proof_of_max_words_entail_wit_7_3 : max_words_entail_wit_7_3.
Axiom proof_of_max_words_entail_wit_7_4 : max_words_entail_wit_7_4.
Axiom proof_of_max_words_entail_wit_7_5 : max_words_entail_wit_7_5.
Axiom proof_of_max_words_entail_wit_8 : max_words_entail_wit_8.
Axiom proof_of_max_words_entail_wit_9 : max_words_entail_wit_9.
Axiom proof_of_max_words_entail_wit_10 : max_words_entail_wit_10.
Axiom proof_of_max_words_entail_wit_11 : max_words_entail_wit_11.
Axiom proof_of_max_words_entail_wit_12 : max_words_entail_wit_12.
Axiom proof_of_max_words_entail_wit_13 : max_words_entail_wit_13.
Axiom proof_of_max_words_entail_wit_14 : max_words_entail_wit_14.
Axiom proof_of_max_words_entail_wit_15_1 : max_words_entail_wit_15_1.
Axiom proof_of_max_words_entail_wit_15_2 : max_words_entail_wit_15_2.
Axiom proof_of_max_words_entail_wit_16 : max_words_entail_wit_16.
Axiom proof_of_max_words_entail_wit_17 : max_words_entail_wit_17.
Axiom proof_of_max_words_entail_wit_18 : max_words_entail_wit_18.
Axiom proof_of_max_words_entail_wit_19 : max_words_entail_wit_19.
Axiom proof_of_max_words_entail_wit_20 : max_words_entail_wit_20.
Axiom proof_of_max_words_entail_wit_21 : max_words_entail_wit_21.
Axiom proof_of_max_words_entail_wit_22 : max_words_entail_wit_22.
Axiom proof_of_max_words_entail_wit_23 : max_words_entail_wit_23.
Axiom proof_of_max_words_entail_wit_24_1 : max_words_entail_wit_24_1.
Axiom proof_of_max_words_entail_wit_24_2 : max_words_entail_wit_24_2.
Axiom proof_of_max_words_entail_wit_25_1 : max_words_entail_wit_25_1.
Axiom proof_of_max_words_entail_wit_25_2 : max_words_entail_wit_25_2.
Axiom proof_of_max_words_entail_wit_26 : max_words_entail_wit_26.
Axiom proof_of_max_words_return_wit_1 : max_words_return_wit_1.
Axiom proof_of_max_words_partial_solve_wit_1 : max_words_partial_solve_wit_1.
Axiom proof_of_max_words_partial_solve_wit_2 : max_words_partial_solve_wit_2.
Axiom proof_of_max_words_partial_solve_wit_3 : max_words_partial_solve_wit_3.
Axiom proof_of_max_words_partial_solve_wit_4 : max_words_partial_solve_wit_4.
Axiom proof_of_max_words_partial_solve_wit_5 : max_words_partial_solve_wit_5.
Axiom proof_of_max_words_partial_solve_wit_6 : max_words_partial_solve_wit_6.
Axiom proof_of_max_words_partial_solve_wit_7 : max_words_partial_solve_wit_7.
Axiom proof_of_max_words_partial_solve_wit_8 : max_words_partial_solve_wit_8.
Axiom proof_of_max_words_partial_solve_wit_9 : max_words_partial_solve_wit_9.
Axiom proof_of_max_words_partial_solve_wit_10 : max_words_partial_solve_wit_10.
Axiom proof_of_max_words_partial_solve_wit_11 : max_words_partial_solve_wit_11.
Axiom proof_of_max_words_partial_solve_wit_12 : max_words_partial_solve_wit_12.
Axiom proof_of_max_words_partial_solve_wit_13 : max_words_partial_solve_wit_13.
Axiom proof_of_max_words_partial_solve_wit_14 : max_words_partial_solve_wit_14.
Axiom proof_of_max_words_partial_solve_wit_15 : max_words_partial_solve_wit_15.
Axiom proof_of_max_words_partial_solve_wit_16 : max_words_partial_solve_wit_16.

End VC_Correct.
