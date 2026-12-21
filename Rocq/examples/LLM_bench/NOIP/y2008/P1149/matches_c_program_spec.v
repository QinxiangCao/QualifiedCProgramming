From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1149 Require Export matches_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1149.matches_lib.
Module Export ProgramPredicates := matches_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module match_equations.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as cost)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  (IntArray.undef_full cost 19999 )))
  (fun '((_ as n), (_ as cost)) retval =>
  (EX (q: (@list Z)) ,
  “ (MatchSpec n retval ) ”
  &&  “ (((@Zlength Z) (q)) = 19999) ”
  &&  (IntArray.full cost 19999 q )))
  F.
End WithCEnv.
End match_equations.
Module match_digit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun digit =>
  (“ (0 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  emp))
  (fun digit retval =>
  (“ (retval = (DigitCost (digit))) ”
  &&  “ (2 <= retval) ”
  &&  “ (retval <= 7) ”
  &&  emp))
  F.
End WithCEnv.
End match_digit.
End Specs.

Module FnPtrSpec.
Module match_equations.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "match_equations" ) ) Specs.match_equations.default.
End WithCEnv.
End match_equations.
Module match_digit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "match_digit" ) ) Specs.match_digit.default.
End WithCEnv.
End match_digit.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
