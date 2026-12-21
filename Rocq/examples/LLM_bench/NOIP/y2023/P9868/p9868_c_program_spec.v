From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2023.P9868 Require Export p9868_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2023.P9868.p9868_lib.
Module Export ProgramPredicates := p9868_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module dictionary_winners.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * (CT_array (i32) (Some 3000));  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (dictionary: (@list (@list Z))),
ALL (initial_minimums: (@list Z)),
ALL (initial_maximums: (@list Z)),
ALL (initial_winners: (@list Z)),
HoareFun ([i32; i32;  * (CT_array (i32) (Some 3000));  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as count), ((_ as width), ((_ as words), ((_ as minimum_letters), ((_ as maximum_letters), (_ as winners)))))) =>
  (“ (1 <= count) ”
  &&  “ (count <= 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count initial_minimums )
  **  (IntArray.full maximum_letters count initial_maximums )
  **  (IntArray.full winners count initial_winners )))
  (fun '((_ as count), ((_ as width), ((_ as words), ((_ as minimum_letters), ((_ as maximum_letters), (_ as winners)))))) (_ : unit) =>
  (EX (minimums: (@list Z))  (maximums: (@list Z))  (flags: (@list Z)) ,
  “ (DictionaryWinnerPrefix dictionary count width flags count ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )
  **  (IntArray.full minimum_letters count minimums )
  **  (IntArray.full maximum_letters count maximums )
  **  (IntArray.full winners count flags )))
  F.
End WithCEnv.
End dictionary_winners.
Module word_extreme.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * (CT_array (i32) (Some 3000)); i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (dictionary: (@list (@list Z))),
HoareFun ([ * (CT_array (i32) (Some 3000)); i32; i32; i32], i32)%ctype
  (fun '((_ as words), ((_ as row), ((_ as width), (_ as find_maximum)))) =>
  (“ (0 <= row) ”
  &&  “ (row < 3000) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 3000) ”
  &&  “ (0 <= find_maximum) ”
  &&  “ (find_maximum <= 1) ”
  &&  (IntArray2.full words 3000 3000 dictionary )))
  (fun '((_ as words), ((_ as row), ((_ as width), (_ as find_maximum)))) retval =>
  (“ (LetterExtreme find_maximum ((@Znth (@list Z)) (row) (dictionary) ((@nil Z))) width retval ) ”
  &&  (IntArray2.full words 3000 3000 dictionary )))
  F.
End WithCEnv.
End word_extreme.
End Specs.

Module FnPtrSpec.
Module dictionary_winners.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "dictionary_winners" ) ) Specs.dictionary_winners.default.
End WithCEnv.
End dictionary_winners.
Module word_extreme.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "word_extreme" ) ) Specs.word_extreme.default.
End WithCEnv.
End word_extreme.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
