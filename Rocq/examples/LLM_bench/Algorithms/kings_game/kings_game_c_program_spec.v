From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.kings_game Require Export kings_game_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.kings_game.kings_game_lib.
Module Export ProgramPredicates := kings_game_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module kings_game.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (input_flat: (@list Z)),
ALL (input: (@list minister)),
HoareFun ([ * i32; i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as ministers), ((_ as n), ((_ as king_left), ((_ as king_right), (_ as ans))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.undef_full ans (2 * n ) )))
  (fun '((_ as ministers), ((_ as n), ((_ as king_left), ((_ as king_right), (_ as ans))))) (_ : unit) =>
  (EX (output_flat: (@list Z))  (output: (@list minister)) ,
  “ (FlatMinisters output_flat output ) ”
  &&  “ (KingsGameResult input king_left output ) ”
  &&  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) output_flat )))
  F.
End WithCEnv.
End kings_game.
Module swap_ministers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (flat: (@list Z)),
ALL (ps: (@list minister)),
HoareFun ([ * i32; i32; i32; i32], void)%ctype
  (fun '((_ as a), ((_ as n), ((_ as i), (_ as j)))) =>
  (“ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength minister) (ps)) = n) ”
  &&  “ (FlatMinisters flat ps ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  (IntArray.full a (2 * n ) flat )))
  (fun '((_ as a), ((_ as n), ((_ as i), (_ as j)))) (_ : unit) =>
  (“ (FlatMinisters (minister_swap_flat (flat) (i) (j)) (minister_swap (ps) (i) (j)) ) ”
  &&  “ (MinisterPermutation ps (minister_swap (ps) (i) (j)) ) ”
  &&  (IntArray.full a (2 * n ) (minister_swap_flat (flat) (i) (j)) )))
  F.
End WithCEnv.
End swap_ministers.
End Specs.

Module FnPtrSpec.
Module kings_game.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "kings_game" ) ) Specs.kings_game.default.
End WithCEnv.
End kings_game.
Module swap_ministers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_ministers" ) ) Specs.swap_ministers.default.
End WithCEnv.
End swap_ministers.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
