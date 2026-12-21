From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P096_1436F_sum_over_subsets_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_lib.
Module Export ProgramPredicates := P096_1436F_sum_over_subsets_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64;  * i64;  * i64;  * i64; i32], i64)%ctype :=
  fun F =>
ALL (vals: (@list Z)),
ALL (freq: (@list Z)),
HoareFun ([ * i64;  * i64;  * i64;  * i64; i32], i64)%ctype
  (fun '((_ as cnt), ((_ as sum), ((_ as sqsum), ((_ as ans), (_ as maxv))))) =>
  (EX (cnts: (@list Z))  (sums: (@list Z))  (squares: (@list Z)) ,
  “ (Pre vals freq ) ”
  &&  “ (1 <= ((@Zlength Z) (vals))) ”
  &&  “ (((@Zlength Z) (vals)) <= 100000) ”
  &&  “ (((@Zlength Z) (freq)) = ((@Zlength Z) (vals))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (vals)))) -> ((1 <= (Znth i vals 0)) /\ ((Znth i vals 0) <= 100000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (freq)))) -> ((1 <= (Znth i freq 0)) /\ ((Znth i freq 0) <= 1000000000))) ”
  &&  “ (maxv = (maximum_value (vals))) ”
  &&  “ (aggregate_arrays vals freq cnts sums squares maxv ) ”
  &&  (Int64Array.full cnt (maxv + 1 ) cnts )
  **  (Int64Array.full sum (maxv + 1 ) sums )
  **  (Int64Array.full sqsum (maxv + 1 ) squares )
  **  (Int64Array.full_shape ans (maxv + 1 ) )))
  (fun '((_ as cnt), ((_ as sum), ((_ as sqsum), ((_ as ans), (_ as maxv))))) retval =>
  (EX (cnts_2: (@list Z))  (sums_2: (@list Z))  (squares_2: (@list Z)) ,
  “ (Spec vals freq retval ) ”
  &&  “ (aggregate_arrays vals freq cnts_2 sums_2 squares_2 maxv ) ”
  &&  (Int64Array.full cnt (maxv + 1 ) cnts_2 )
  **  (Int64Array.full sum (maxv + 1 ) sums_2 )
  **  (Int64Array.full sqsum (maxv + 1 ) squares_2 )
  **  (Int64Array.full_shape ans (maxv + 1 ) )))
  F.
End WithCEnv.
End solver.
Module pool_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64], i64)%ctype
  (fun '((_ as k), ((_ as S), (_ as S2))) =>
  (“ (0 <= k) ”
  &&  “ (k <= 100000000000000) ”
  &&  “ (0 <= S) ”
  &&  “ (S < 998244353) ”
  &&  “ (0 <= S2) ”
  &&  “ (S2 < 998244353) ”
  &&  emp))
  (fun '((_ as k), ((_ as S), (_ as S2))) retval =>
  (“ (retval = (pool_closed_form (k) (S) (S2))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  emp))
  F.
End WithCEnv.
End pool_sum.
Module powmod.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as b), (_ as e)) =>
  (“ (0 <= b) ”
  &&  “ (b < 998244353) ”
  &&  “ (0 <= e) ”
  &&  “ (e <= 100000000000000) ”
  &&  emp))
  (fun '((_ as b), (_ as e)) retval =>
  (“ (retval = (pow_mod (b) (e))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  emp))
  F.
End WithCEnv.
End powmod.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module pool_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "pool_sum" ) ) Specs.pool_sum.default.
End WithCEnv.
End pool_sum.
Module powmod.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "powmod" ) ) Specs.powmod.default.
End WithCEnv.
End powmod.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
