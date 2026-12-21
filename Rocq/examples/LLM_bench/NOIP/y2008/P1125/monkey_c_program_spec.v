From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1125 Require Export monkey_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1125.monkey_lib.
Module Export ProgramPredicates := monkey_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module lucky_word.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (word: (@list Z)),
HoareFun ([i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as letters), (_ as freq))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.undef_full freq 26 )))
  (fun '((_ as n), ((_ as letters), (_ as freq))) retval =>
  (EX (counts: (@list Z)) ,
  “ (LuckyWordSpec word retval ) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )))
  F.
End WithCEnv.
End lucky_word.
Module is_prime_small.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (0 <= x) ”
  &&  “ (x <= 99) ”
  &&  emp))
  (fun x retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (MonkeyPrime x ) ”
  &&  emp)
  (“ (retval = 0) ”
  &&  “ ~((MonkeyPrime x )) ”
  &&  emp)))
  F.
End WithCEnv.
End is_prime_small.
End Specs.

Module FnPtrSpec.
Module lucky_word.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "lucky_word" ) ) Specs.lucky_word.default.
End WithCEnv.
End lucky_word.
Module is_prime_small.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "is_prime_small" ) ) Specs.is_prime_small.default.
End WithCEnv.
End is_prime_small.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
