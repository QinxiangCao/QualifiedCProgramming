From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P012_1326A_bad_ugly_numbers_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_lib.
Module Export ProgramPredicates := P012_1326A_bad_ugly_numbers_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i8], i32)%ctype :=
  fun F =>
HoareFun ([i32;  * i8], i32)%ctype
  (fun '((_ as n), (_ as out)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (CharArray.undef_full out 100001 )))
  (fun '((_ as n), (_ as out)) retval =>
(orp
  (“ (retval = (-1)) ”
  &&  “ (Spec n (@None (@list Z)) ) ”
  &&  (CharArray.undef_full out 100001 ))
  (EX (digits: (@list Z))  (chars: (@list Z)) ,
  “ (Spec n ((@Some (@list Z)) (digits)) ) ”
  &&  “ (((@Zlength Z) (chars)) = ((@Zlength Z) (digits))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (digits)))) -> ((Znth i chars 0) = ((Znth i digits 0) + 48 ))) ”
  &&  “ (retval = ((@Zlength Z) (digits))) ”
  &&  (CharArray.full out (((@Zlength Z) (chars)) + 1 ) ((@app Z) (chars) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (chars)) + 1 ) 100001 ))))
  F.
End WithCEnv.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
