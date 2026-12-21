From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2001.P1026 Require Export p1026_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.NOIP.y2001.P1026.p1026_lib.
Module Export ProgramPredicates := p1026_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module max_words.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * (CT_array (i32) (Some 201));  * i32;  * i32;  * (CT_array (i32) (Some 201));  * (CT_array (i32) (Some 41))], i32)%ctype :=
  fun F =>
ALL (input_n: Z),
ALL (input_k: Z),
ALL (input_s: Z),
ALL (input_text: Z),
ALL (input_words: Z),
ALL (input_lengths: Z),
ALL (input_ending: Z),
ALL (input_cnt: Z),
ALL (input_dp: Z),
ALL (text_l: (@list Z)),
ALL (lengths_l: (@list Z)),
ALL (words_l: (@list (@list Z))),
ALL (initial_ending_cells: (@list (@option Z))),
ALL (initial_cnt_cells: (@list (@list (@option Z)))),
ALL (initial_dp_cells: (@list (@list (@option Z)))),
HoareFun ([i32; i32; i32;  * i32;  * (CT_array (i32) (Some 201));  * i32;  * i32;  * (CT_array (i32) (Some 201));  * (CT_array (i32) (Some 41))], i32)%ctype
  (fun '((_ as n), ((_ as k), ((_ as s), ((_ as text), ((_ as words), ((_ as lengths), ((_ as ending), ((_ as cnt), (_ as dp))))))))) =>
  (“ (n = input_n) ”
  &&  “ (k = input_k) ”
  &&  “ (s = input_s) ”
  &&  “ (text = input_text) ”
  &&  “ (words = input_words) ”
  &&  “ (lengths = input_lengths) ”
  &&  “ (ending = input_ending) ”
  &&  “ (cnt = input_cnt) ”
  &&  “ (dp = input_dp) ”
  &&  “ (2 <= input_k) ”
  &&  “ (input_k <= 40) ”
  &&  “ (1 <= input_s) ”
  &&  “ (input_s <= 6) ”
  &&  “ (1 <= input_n) ”
  &&  “ (input_n <= 200) ”
  &&  “ (input_k <= input_n) ”
  &&  “ (((@Zlength Z) (text_l)) = input_n) ”
  &&  “ (((@Zlength Z) (lengths_l)) = input_s) ”
  &&  “ (((@Zlength (@list Z)) (words_l)) = input_s) ”
  &&  “ forall (character_index : Z), (((0 <= character_index) /\ (character_index < input_n)) -> ((0 <= ((@Znth Z) (character_index) (text_l) (0))) /\ (((@Znth Z) (character_index) (text_l) (0)) <= 25))) ”
  &&  “ forall (word_index : Z), (((0 <= word_index) /\ (word_index < input_s)) -> (((1 <= ((@Znth Z) (word_index) (lengths_l) (0))) /\ (((@Znth Z) (word_index) (lengths_l) (0)) <= 201)) /\ forall (character_index : Z), ((((0 <= character_index) /\ (character_index < ((@Znth Z) (word_index) (lengths_l) (0)))) /\ (character_index < 200)) -> ((0 <= ((@Znth Z) (character_index) (((@Znth (@list Z)) (word_index) (words_l) ((@nil Z)))) (0))) /\ (((@Znth Z) (character_index) (((@Znth (@list Z)) (word_index) (words_l) ((@nil Z)))) (0)) <= 25))))) ”
  &&  “ ((@Forall (@option Z)) ((@eq (@option Z)) ((@None Z))) initial_ending_cells ) ”
  &&  “ ((@Forall (@list (@option Z))) ((@Forall (@option Z)) (((@eq (@option Z)) ((@None Z))))) initial_cnt_cells ) ”
  &&  “ ((@Forall (@list (@option Z))) ((@Forall (@option Z)) (((@eq (@option Z)) ((@None Z))))) initial_dp_cells ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray2.full input_words input_s 201 words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_ending 200 initial_ending_cells )
  **  (IntArray2.mixed_full input_cnt 201 201 initial_cnt_cells )
  **  (IntArray2.mixed_full input_dp 201 41 initial_dp_cells )))
  (fun '((_ as n), ((_ as k), ((_ as s), ((_ as text), ((_ as words), ((_ as lengths), ((_ as ending), ((_ as cnt), (_ as dp))))))))) retval =>
  (EX (ending_cells: (@list (@option Z)))  (ending_values: (@list Z))  (cnt_values: (@list (@list Z)))  (dp_values: (@list (@list Z))) ,
  “ (MaximumWordCount input_n input_k input_s text_l ((@concat Z) (words_l)) lengths_l retval ) ”
  &&  “ (((@Zlength Z) (ending_values)) = input_n) ”
  &&  “ (EarliestEnd text_l ((@concat Z) (words_l)) lengths_l ending_values ) ”
  &&  “ (MixedPrefixCells ending_cells ending_values input_n ) ”
  &&  (IntArray.full input_text input_n text_l )
  **  (IntArray2.full input_words input_s 201 words_l )
  **  (IntArray.full input_lengths input_s lengths_l )
  **  (IntArray.mixed_full input_ending 200 ending_cells )
  **  (IntArray2.full input_cnt 201 201 cnt_values )
  **  (IntArray2.full input_dp 201 41 dp_values )))
  F.
End WithCEnv.
End max_words.
End Specs.

Module FnPtrSpec.
Module max_words.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "max_words" ) ) Specs.max_words.default.
End WithCEnv.
End max_words.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
