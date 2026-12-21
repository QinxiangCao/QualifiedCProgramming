From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P082_623B_array_gcd_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_lib.
Module Export ProgramPredicates := P082_623B_array_gcd_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i64; i64;  * i64], i64)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32; i64; i64;  * i64], i64)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as a), ((_ as b), (_ as primes))))) =>
  (“ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full arr n values )
  **  (Int64Array.full_shape primes 256 )))
  (fun '((_ as arr), ((_ as n), ((_ as a), ((_ as b), (_ as primes))))) retval =>
  (“ (Spec a b values retval ) ”
  &&  (IntArray.full arr n values )
  **  (Int64Array.full_shape primes 256 )))
  F.
End WithCEnv.
End solver.
Module cost_for_prime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i64; i64; i64], i64)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32; i64; i64; i64], i64)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as a), ((_ as b), (_ as p))))) =>
  (“ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  (IntArray.full arr n values )))
  (fun '((_ as arr), ((_ as n), ((_ as a), ((_ as b), (_ as p))))) retval =>
(orp
  (“ (CostForPrime values a b p retval ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 2000000000000000) ”
  &&  (IntArray.full arr n values ))
  (“ (CostForPrime values a b p retval ) ”
  &&  “ (retval = 4611686018427387904) ”
  &&  (IntArray.full arr n values ))))
  F.
End WithCEnv.
End cost_for_prime.
Module add_factors.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64;  * i64;  * i32], void)%ctype :=
  fun F =>
ALL (v0: Z),
ALL (k0: Z),
ALL (pre: (@list Z)),
HoareFun ([i64;  * i64;  * i32], void)%ctype
  (fun '((_ as v), ((_ as primes), (_ as nprime))) =>
  (“ (v = v0) ”
  &&  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  ((nprime) # Int  |-> k0)
  **  (Int64Array.seg primes 0 k0 pre )
  **  (Int64Array.seg_shape primes k0 256 )))
  (fun '((_ as v), ((_ as primes), (_ as nprime))) (_ : unit) =>
  (EX (fs: (@list Z)) ,
  “ (AddFactorsResult v0 fs ) ”
  &&  “ (0 <= ((@Zlength Z) (fs))) ”
  &&  “ (((@Zlength Z) (fs)) <= 30) ”
  &&  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.seg primes 0 (k0 + ((@Zlength Z) (fs)) ) ((@app Z) (pre) (fs)) )
  **  (Int64Array.seg_shape primes (k0 + ((@Zlength Z) (fs)) ) 256 )))
  F.
End WithCEnv.
End add_factors.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module cost_for_prime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cost_for_prime" ) ) Specs.cost_for_prime.default.
End WithCEnv.
End cost_for_prime.
Module add_factors.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "add_factors" ) ) Specs.add_factors.default.
End WithCEnv.
End add_factors.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
