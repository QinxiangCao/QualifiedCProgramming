From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14635 Require Export p14635_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2025.P14635.p14635_lib.
Module Export ProgramPredicates := p14635_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module maximum_candies.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i64], i64)%ctype :=
  fun F =>
ALL (original_odd: (@list Z)),
ALL (original_even: (@list Z)),
ALL (initial_buffer: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32; i32; i64], i64)%ctype
  (fun '((_ as odd_prices), ((_ as even_prices), ((_ as scratch), ((_ as count), (_ as budget))))) =>
  (“ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 1000000000000000000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 initial_buffer )))
  (fun '((_ as odd_prices), ((_ as even_prices), ((_ as scratch), ((_ as count), (_ as budget))))) retval =>
  (EX (after_odd: (@list Z))  (buffer: (@list Z)) ,
  “ (MaximumAffordableCandyCount ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (original_even)) budget retval ) ”
  &&  (IntArray.full odd_prices 100000 after_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )))
  F.
End WithCEnv.
End maximum_candies.
Module sort_prices.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (original: (@list Z)),
ALL (initial_buffer: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32], void)%ctype
  (fun '((_ as prices), ((_ as scratch), ((_ as begin), (_ as finish)))) =>
  (“ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) ) ”
  &&  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )))
  (fun '((_ as prices), ((_ as scratch), ((_ as begin), (_ as finish)))) (_ : unit) =>
  (EX (sorted: (@list Z))  (buffer: (@list Z)) ,
  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (sorted)) ) ”
  &&  “ (increasing ((@sublist Z) (begin) (finish) (sorted)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  (IntArray.full prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )))
  F.
End WithCEnv.
End sort_prices.
End Specs.

Module FnPtrSpec.
Module maximum_candies.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "maximum_candies" ) ) Specs.maximum_candies.default.
End WithCEnv.
End maximum_candies.
Module sort_prices.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_prices" ) ) Specs.sort_prices.default.
End WithCEnv.
End sort_prices.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
