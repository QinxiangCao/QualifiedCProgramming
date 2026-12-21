From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P064_223C_partial_sums_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib.
Module Export ProgramPredicates := P064_223C_partial_sums_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64; i32; i64;  * i64;  * i64], void)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i64; i32; i64;  * i64;  * i64], void)%ctype
  (fun '((_ as a), ((_ as n), ((_ as k), ((_ as out), (_ as coef))))) =>
  (“ (0 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_full coef n )))
  (fun '((_ as a), ((_ as n), ((_ as k), ((_ as out), (_ as coef))))) (_ : unit) =>
(orp
  (EX (out_spec: (@list Z)) ,
  “ (Spec k values out_spec ) ”
  &&  “ (k = 0) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full out n out_spec )
  **  (Int64Array.undef_full coef n ))
  (EX (out_spec_2: (@list Z)) ,
  “ (Spec k values out_spec_2 ) ”
  &&  “ (k <> 0) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full out n out_spec_2 )
  **  (Int64Array.full_shape coef n ))))
  F.
End WithCEnv.
End solver.
Module power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as b), (_ as e)) =>
  (“ (0 <= b) ”
  &&  “ (b < 1000000007) ”
  &&  “ (0 <= e) ”
  &&  “ (e <= 1000000007) ”
  &&  emp))
  (fun '((_ as b), (_ as e)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  “ (ModPower b e retval ) ”
  &&  emp))
  F.
End WithCEnv.
End power.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "power" ) ) Specs.power.default.
End WithCEnv.
End power.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
