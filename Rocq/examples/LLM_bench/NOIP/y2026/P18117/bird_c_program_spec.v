From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2026.P18117 Require Export bird_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2026.P18117.bird_lib.
Module Export ProgramPredicates := bird_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module count_echoes.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i64;  * i64;  * i64;  * i64;  * i64;  * i64], i64)%ctype :=
  fun F =>
ALL (a: (@list Z)),
ALL (ps: (@list Z)),
ALL (ips: (@list Z)),
ALL (sums: (@list Z)),
ALL (fs: (@list Z)),
ALL (gs: (@list Z)),
ALL (ws: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i64;  * i64;  * i64;  * i64;  * i64;  * i64], i64)%ctype
  (fun '((_ as n), ((_ as p), ((_ as initial), ((_ as powers), ((_ as inverse_powers), ((_ as power_sum), ((_ as complete), ((_ as weighted_last), (_ as walls))))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= 1000000006) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((0 <= ((@Znth Z) (k) (a) (0))) /\ (((@Znth Z) (k) (a) (0)) <= n))) ”
  &&  “ (((@Zlength Z) (a)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (ps)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (ips)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (sums)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (fs)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (gs)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (ws)) = (n + 2 )) ”
  &&  (IntArray.full initial (n + 2 ) a )
  **  (Int64Array.full powers (n + 2 ) ps )
  **  (Int64Array.full inverse_powers (n + 2 ) ips )
  **  (Int64Array.full power_sum (n + 2 ) sums )
  **  (Int64Array.full complete (n + 2 ) fs )
  **  (Int64Array.full weighted_last (n + 2 ) gs )
  **  (Int64Array.full walls (n + 2 ) ws )))
  (fun '((_ as n), ((_ as p), ((_ as initial), ((_ as powers), ((_ as inverse_powers), ((_ as power_sum), ((_ as complete), ((_ as weighted_last), (_ as walls))))))))) retval =>
  (EX (ps1: (@list Z))  (ips1: (@list Z))  (sums1: (@list Z))  (fs1: (@list Z))  (gs1: (@list Z))  (ws1: (@list Z)) ,
  “ (BirdSpec ((@sublist Z) (1) ((n + 1 )) (a)) n p retval ) ”
  &&  “ (((@Zlength Z) (a)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (ps1)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (ips1)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (sums1)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (fs1)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (gs1)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (ws1)) = (n + 2 )) ”
  &&  (IntArray.full initial (n + 2 ) a )
  **  (Int64Array.full powers (n + 2 ) ps1 )
  **  (Int64Array.full inverse_powers (n + 2 ) ips1 )
  **  (Int64Array.full power_sum (n + 2 ) sums1 )
  **  (Int64Array.full complete (n + 2 ) fs1 )
  **  (Int64Array.full weighted_last (n + 2 ) gs1 )
  **  (Int64Array.full walls (n + 2 ) ws1 )))
  F.
End WithCEnv.
End count_echoes.
Module mod_power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as base), (_ as exponent)) =>
  (“ (0 <= base) ”
  &&  “ (base < 1000000007) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= INT64_MAX) ”
  &&  emp))
  (fun '((_ as base), (_ as exponent)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  “ (ModularPower base exponent 1000000007 retval ) ”
  &&  emp))
  F.
End WithCEnv.
End mod_power.
End Specs.

Module FnPtrSpec.
Module count_echoes.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_echoes" ) ) Specs.count_echoes.default.
End WithCEnv.
End count_echoes.
Module mod_power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mod_power" ) ) Specs.mod_power.default.
End WithCEnv.
End mod_power.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
