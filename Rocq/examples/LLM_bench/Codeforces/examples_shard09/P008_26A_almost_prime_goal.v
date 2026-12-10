From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun n =>
  (“ (1 <= n) ”
  &&  “ (n <= 3000) ”
  &&  emp))
  (fun n retval =>
  (“ (Spec n retval ) ”
  &&  emp))
  F.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)),
  ((( &( "p" ) )) # Int  |->_)
  **  (IntArray.full ( &( "ndiv" ) ) 3005 ((@repeat_Z Z) (0) (3005)) )
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (counts: (@list Z)) (p: Z)  (PreH1 : (p <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= (n + 1 ))) (PreH6 : (((@Zlength Z) (counts)) = 3005)) (PreH7 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (counts: (@list Z)) (t: Z) (p: Z) (m: Z)  (PreH1 : (m <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p ))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t ))) (PreH11 : (((@Zlength Z) (counts)) = 3005)) (PreH12 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))) -> (In q ps )))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 ((@replace_Znth Z) (m) (((Znth m counts 0) + 1 )) (counts)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ ((m + p ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + p )) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (counts: (@list Z)) (t: Z) (p: Z) (m: Z)  (PreH1 : (m <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p ))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t ))) (PreH11 : (((@Zlength Z) (counts)) = 3005)) (PreH12 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))) -> (In q ps )))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (((Znth m counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth m counts 0) + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (counts: (@list Z)) (t: Z) (p: Z) (m: Z)  (PreH1 : (m <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p ))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t ))) (PreH11 : (((@Zlength Z) (counts)) = 3005)) (PreH12 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))) -> (In q ps )))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (counts: (@list Z)) (t: Z) (p: Z) (m: Z)  (PreH1 : (m > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p ))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t ))) (PreH11 : (((@Zlength Z) (counts)) = 3005)) (PreH12 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))) -> (In q ps )))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (counts: (@list Z)) (t: Z) (p: Z) (m: Z)  (PreH1 : (m > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p ))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t ))) (PreH11 : (((@Zlength Z) (counts)) = 3005)) (PreH12 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))) -> (In q ps )))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (counts: (@list Z)) (p: Z)  (PreH1 : ((Znth p counts 0) <> 0)) (PreH2 : (p <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (2 <= p)) (PreH6 : (p <= (n + 1 ))) (PreH7 : (((@Zlength Z) (counts)) = 3005)) (PreH8 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (counts: (@list Z)) (p: Z)  (PreH1 : ((Znth p counts 0) <> 0)) (PreH2 : (p <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (2 <= p)) (PreH6 : (p <= (n + 1 ))) (PreH7 : (((@Zlength Z) (counts)) = 3005)) (PreH8 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (n: Z) (counts: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) (PreH3 : (((@Zlength Z) (counts)) = 3005)) (PreH4 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_11 :=
forall (n: Z) (counts: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) (PreH3 : (((@Zlength Z) (counts)) = 3005)) (PreH4 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (1 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= (v - 1 ))) (PreH8 : (Spec (v - 1 ) cnt )) (PreH9 : (((@Zlength Z) (counts)) = 3005)) (PreH10 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_13 :=
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : ((Znth v counts 0) = 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= (v - 1 ))) (PreH9 : (Spec (v - 1 ) cnt )) (PreH10 : (((@Zlength Z) (counts)) = 3005)) (PreH11 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
|--
  “ ((cnt + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cnt + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : ((Znth v counts 0) = 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= (v - 1 ))) (PreH9 : (Spec (v - 1 ) cnt )) (PreH10 : (((@Zlength Z) (counts)) = 3005)) (PreH11 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : ((Znth v counts 0) = 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= (v - 1 ))) (PreH9 : (Spec (v - 1 ) cnt )) (PreH10 : (((@Zlength Z) (counts)) = 3005)) (PreH11 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "cnt" ) )) # Int  |-> (cnt + 1 ))
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : ((Znth v counts 0) = 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= (v - 1 ))) (PreH9 : (Spec (v - 1 ) cnt )) (PreH10 : (((@Zlength Z) (counts)) = 3005)) (PreH11 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "cnt" ) )) # Int  |-> (cnt + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : ((Znth v counts 0) <> 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= (v - 1 ))) (PreH9 : (Spec (v - 1 ) cnt )) (PreH10 : (((@Zlength Z) (counts)) = 3005)) (PreH11 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_18 :=
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : ((Znth v counts 0) <> 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= (v - 1 ))) (PreH9 : (Spec (v - 1 ) cnt )) (PreH10 : (((@Zlength Z) (counts)) = 3005)) (PreH11 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)),
  (IntArray.full ( &( "ndiv" ) ) 3005 ((@repeat_Z Z) (0) (3005)) )
|--
  EX (counts: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 3000) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (counts)) = 3005) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (2 - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < 2)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < 2)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps ))))) ”
  &&  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
) \/
(
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)),
  TT && emp 
|--
  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x ((@repeat_Z Z) (0) (3005)) 0)) /\ ((Znth x ((@repeat_Z Z) (0) (3005)) 0) <= (2 - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x ((@repeat_Z Z) (0) (3005)) 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < 2)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < 2)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps ))))) ”
  &&  “ (((@Zlength Z) (((@repeat_Z Z) (0) (3005)))) = 3005) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)),
  forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x ((@repeat_Z Z) (0) (3005)) 0)) /\ ((Znth x ((@repeat_Z Z) (0) (3005)) 0) <= (2 - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x ((@repeat_Z Z) (0) (3005)) 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < 2)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < 2)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)),
  (((@Zlength Z) (((@repeat_Z Z) (0) (3005)))) = 3005)
.

Definition solver_entail_wit_2 :=
(
forall (n: Z) (counts: (@list Z)) (p: Z)  (PreH1 : ((Znth p counts 0) = 0)) (PreH2 : (p <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (2 <= p)) (PreH6 : (p <= (n + 1 ))) (PreH7 : (((@Zlength Z) (counts)) = 3005)) (PreH8 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  EX (counts_2: (@list Z))  (t: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 3000) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= n) ”
  &&  “ forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a)) ”
  &&  “ (p <= p) ”
  &&  “ (p <= (n + p )) ”
  &&  “ (1 <= t) ”
  &&  “ (p = (p * t )) ”
  &&  “ (((@Zlength Z) (counts_2)) = 3005) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts_2 0)) /\ ((Znth x counts_2 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts_2 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < p)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < p)))) -> (In q ps ))))) ”
  &&  (IntArray.full ( &( "ndiv" ) ) 3005 counts_2 )
) \/
(
forall (n: Z) (counts: (@list Z)) (p: Z)  (PreH1 : ((Znth p counts 0) = 0)) (PreH2 : (p <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (2 <= p)) (PreH6 : (p <= (n + 1 ))) (PreH7 : (((@Zlength Z) (counts)) = 3005)) (PreH8 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))),
  TT && emp 
|--
  EX (t: Z) ,
  “ forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a)) ”
  &&  “ (p <= p) ”
  &&  “ (p <= (n + p )) ”
  &&  “ (1 <= t) ”
  &&  “ (p = (p * t )) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < p)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < p)))) -> (In q ps ))))) ”
  &&  emp
).

Definition solver_entail_wit_3 :=
(
forall (n: Z) (counts: (@list Z)) (t: Z) (p: Z) (m: Z)  (PreH1 : (m <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p ))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t ))) (PreH11 : (((@Zlength Z) (counts)) = 3005)) (PreH12 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))) -> (In q ps )))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 ((@replace_Znth Z) (m) (((Znth m counts 0) + 1 )) (counts)) )
|--
  EX (counts_2: (@list Z))  (t_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 3000) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= n) ”
  &&  “ forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a)) ”
  &&  “ (p <= (m + p )) ”
  &&  “ ((m + p ) <= (n + p )) ”
  &&  “ (1 <= t_2) ”
  &&  “ ((m + p ) = (p * t_2 )) ”
  &&  “ (((@Zlength Z) (counts_2)) = 3005) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts_2 0)) /\ ((Znth x counts_2 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts_2 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < (m + p ))))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < (m + p ))))) -> (In q ps ))))) ”
  &&  (IntArray.full ( &( "ndiv" ) ) 3005 counts_2 )
) \/
(
forall (n: Z) (counts: (@list Z)) (t: Z) (p: Z) (m: Z)  (PreH1 : (m <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p ))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t ))) (PreH11 : (((@Zlength Z) (counts)) = 3005)) (PreH12 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))) -> (In q ps )))))),
  TT && emp 
|--
  EX (t_2: Z) ,
  “ (p <= ((p * t ) + p )) ”
  &&  “ (((p * t ) + p ) <= (n + p )) ”
  &&  “ (1 <= t_2) ”
  &&  “ (((p * t ) + p ) = (p * t_2 )) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((p * t )) (((Znth (p * t ) counts 0) + 1 )) (counts)))) = 3005) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x ((@replace_Znth Z) ((p * t )) (((Znth (p * t ) counts 0) + 1 )) (counts)) 0)) /\ ((Znth x ((@replace_Znth Z) ((p * t )) (((Znth (p * t ) counts 0) + 1 )) (counts)) 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x ((@replace_Znth Z) ((p * t )) (((Znth (p * t ) counts 0) + 1 )) (counts)) 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < ((p * t ) + p ))))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < ((p * t ) + p ))))) -> (In q ps ))))) ”
  &&  emp
).

Definition solver_entail_wit_4 :=
(
forall (n: Z) (counts: (@list Z)) (p: Z)  (PreH1 : (p > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= (n + 1 ))) (PreH6 : (((@Zlength Z) (counts)) = 3005)) (PreH7 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 3000) ”
  &&  “ (((@Zlength Z) (counts_2)) = 3005) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts_2 0)) /\ ((Znth x counts_2 0) <= (n - 1 ))) /\ ((((Znth x counts_2 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts_2 0) <> 2) /\ ~((AlmostPrime x )))))) ”
  &&  (IntArray.full ( &( "ndiv" ) ) 3005 counts_2 )
) \/
(
forall (n: Z) (counts: (@list Z)) (p: Z)  (PreH1 : (p > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= (n + 1 ))) (PreH6 : (((@Zlength Z) (counts)) = 3005)) (PreH7 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))),
  TT && emp 
|--
  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x )))))) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (n: Z) (counts: (@list Z)) (p: Z)  (PreH1 : (p > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= (n + 1 ))) (PreH6 : (((@Zlength Z) (counts)) = 3005)) (PreH7 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))),
  forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))
.

Definition solver_entail_wit_5_1 :=
(
forall (n: Z) (counts: (@list Z)) (t: Z) (p: Z) (m: Z)  (PreH1 : (m > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p ))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t ))) (PreH11 : (((@Zlength Z) (counts)) = 3005)) (PreH12 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))) -> (In q ps )))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 3000) ”
  &&  “ (2 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (counts_2)) = 3005) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts_2 0)) /\ ((Znth x counts_2 0) <= ((p + 1 ) - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts_2 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < (p + 1 ))) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < (p + 1 ))) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps ))))) ”
  &&  (IntArray.full ( &( "ndiv" ) ) 3005 counts_2 )
) \/
(
forall (n: Z) (counts: (@list Z)) (t: Z) (p: Z) (m: Z)  (PreH1 : (m > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p ))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t ))) (PreH11 : (((@Zlength Z) (counts)) = 3005)) (PreH12 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))) -> (In q ps )))))),
  TT && emp 
|--
  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= ((p + 1 ) - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < (p + 1 ))) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < (p + 1 ))) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps ))))) ”
  &&  emp
).

Definition solver_entail_wit_5_1_split_goal_1 :=
forall (n: Z) (counts: (@list Z)) (t: Z) (p: Z) (m: Z)  (PreH1 : (m > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p ))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t ))) (PreH11 : (((@Zlength Z) (counts)) = 3005)) (PreH12 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))) -> (In q ps )))))),
  forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= ((p + 1 ) - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < (p + 1 ))) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < (p + 1 ))) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))
.

Definition solver_entail_wit_5_2 :=
(
forall (n: Z) (counts: (@list Z)) (p: Z)  (PreH1 : ((Znth p counts 0) <> 0)) (PreH2 : (p <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (2 <= p)) (PreH6 : (p <= (n + 1 ))) (PreH7 : (((@Zlength Z) (counts)) = 3005)) (PreH8 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 3000) ”
  &&  “ (2 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (counts_2)) = 3005) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts_2 0)) /\ ((Znth x counts_2 0) <= ((p + 1 ) - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts_2 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < (p + 1 ))) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < (p + 1 ))) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps ))))) ”
  &&  (IntArray.full ( &( "ndiv" ) ) 3005 counts_2 )
) \/
(
forall (n: Z) (counts: (@list Z)) (p: Z)  (PreH1 : ((Znth p counts 0) <> 0)) (PreH2 : (p <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (2 <= p)) (PreH6 : (p <= (n + 1 ))) (PreH7 : (((@Zlength Z) (counts)) = 3005)) (PreH8 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))),
  TT && emp 
|--
  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= ((p + 1 ) - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < (p + 1 ))) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < (p + 1 ))) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps ))))) ”
  &&  emp
).

Definition solver_entail_wit_5_2_split_goal_1 :=
forall (n: Z) (counts: (@list Z)) (p: Z)  (PreH1 : ((Znth p counts 0) <> 0)) (PreH2 : (p <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (2 <= p)) (PreH6 : (p <= (n + 1 ))) (PreH7 : (((@Zlength Z) (counts)) = 3005)) (PreH8 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))),
  forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= ((p + 1 ) - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < (p + 1 ))) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < (p + 1 ))) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))
.

Definition solver_entail_wit_6 :=
(
forall (n: Z) (counts: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) (PreH3 : (((@Zlength Z) (counts)) = 3005)) (PreH4 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 3000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (1 - 1 )) ”
  &&  “ (Spec (1 - 1 ) 0 ) ”
  &&  “ (((@Zlength Z) (counts_2)) = 3005) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts_2 0)) /\ ((Znth x counts_2 0) <= (n - 1 ))) /\ ((((Znth x counts_2 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts_2 0) <> 2) /\ ~((AlmostPrime x )))))) ”
  &&  (IntArray.full ( &( "ndiv" ) ) 3005 counts_2 )
) \/
(
forall (n: Z) (counts: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) (PreH3 : (((@Zlength Z) (counts)) = 3005)) (PreH4 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  TT && emp 
|--
  “ (Spec (1 - 1 ) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (n: Z) (counts: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) (PreH3 : (((@Zlength Z) (counts)) = 3005)) (PreH4 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (Spec (1 - 1 ) 0 )
.

Definition solver_entail_wit_7_1 :=
(
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : ((Znth v counts 0) = 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= (v - 1 ))) (PreH9 : (Spec (v - 1 ) cnt )) (PreH10 : (((@Zlength Z) (counts)) = 3005)) (PreH11 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 3000) ”
  &&  “ (1 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= (cnt + 1 )) ”
  &&  “ ((cnt + 1 ) <= ((v + 1 ) - 1 )) ”
  &&  “ (Spec ((v + 1 ) - 1 ) (cnt + 1 ) ) ”
  &&  “ (((@Zlength Z) (counts_2)) = 3005) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts_2 0)) /\ ((Znth x counts_2 0) <= (n - 1 ))) /\ ((((Znth x counts_2 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts_2 0) <> 2) /\ ~((AlmostPrime x )))))) ”
  &&  (IntArray.full ( &( "ndiv" ) ) 3005 counts_2 )
) \/
(
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : ((Znth v counts 0) = 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= (v - 1 ))) (PreH9 : (Spec (v - 1 ) cnt )) (PreH10 : (((@Zlength Z) (counts)) = 3005)) (PreH11 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  TT && emp 
|--
  “ (Spec ((v + 1 ) - 1 ) (cnt + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_7_1_split_goal_1 :=
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : ((Znth v counts 0) = 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= (v - 1 ))) (PreH9 : (Spec (v - 1 ) cnt )) (PreH10 : (((@Zlength Z) (counts)) = 3005)) (PreH11 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (Spec ((v + 1 ) - 1 ) (cnt + 1 ) )
.

Definition solver_entail_wit_7_2 :=
(
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : ((Znth v counts 0) <> 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= (v - 1 ))) (PreH9 : (Spec (v - 1 ) cnt )) (PreH10 : (((@Zlength Z) (counts)) = 3005)) (PreH11 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 3000) ”
  &&  “ (1 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= ((v + 1 ) - 1 )) ”
  &&  “ (Spec ((v + 1 ) - 1 ) cnt ) ”
  &&  “ (((@Zlength Z) (counts_2)) = 3005) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts_2 0)) /\ ((Znth x counts_2 0) <= (n - 1 ))) /\ ((((Znth x counts_2 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts_2 0) <> 2) /\ ~((AlmostPrime x )))))) ”
  &&  (IntArray.full ( &( "ndiv" ) ) 3005 counts_2 )
) \/
(
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : ((Znth v counts 0) <> 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= (v - 1 ))) (PreH9 : (Spec (v - 1 ) cnt )) (PreH10 : (((@Zlength Z) (counts)) = 3005)) (PreH11 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  TT && emp 
|--
  “ (Spec ((v + 1 ) - 1 ) cnt ) ”
  &&  emp
).

Definition solver_entail_wit_7_2_split_goal_1 :=
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : ((Znth v counts 0) <> 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1 ))) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= (v - 1 ))) (PreH9 : (Spec (v - 1 ) cnt )) (PreH10 : (((@Zlength Z) (counts)) = 3005)) (PreH11 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (Spec ((v + 1 ) - 1 ) cnt )
.

Definition solver_return_wit_1 :=
(
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (1 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= (v - 1 ))) (PreH8 : (Spec (v - 1 ) cnt )) (PreH9 : (((@Zlength Z) (counts)) = 3005)) (PreH10 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  TT && emp 
|--
  “ (Spec n cnt ) ”
  &&  emp
) \/
(
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (1 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= (v - 1 ))) (PreH8 : (Spec (v - 1 ) cnt )) (PreH9 : (((@Zlength Z) (counts)) = 3005)) (PreH10 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  TT && emp 
|--
  “ (Spec n cnt ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (1 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= (v - 1 ))) (PreH8 : (Spec (v - 1 ) cnt )) (PreH9 : (((@Zlength Z) (counts)) = 3005)) (PreH10 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (Spec n cnt )
.

Definition solver_partial_solve_wit_1 :=
forall (n: Z) (counts: (@list Z)) (p: Z)  (PreH1 : (p <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= (n + 1 ))) (PreH6 : (((@Zlength Z) (counts)) = 3005)) (PreH7 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps )))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  “ (p <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 3000) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (counts)) = 3005) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 2 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))))) /\ forall (q : Z), (((((2 <= q) /\ (q < p)) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) -> (In q ps ))))) ”
  &&  (((( &( "ndiv" ) ) + (p * sizeof(INT)))) # Int  |-> (Znth p counts 0))
  **  (IntArray.missing_i ( &( "ndiv" ) ) p 0 3005 counts )
.

Definition solver_partial_solve_wit_2 :=
forall (n: Z) (counts: (@list Z)) (t: Z) (p: Z) (m: Z)  (PreH1 : (m <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p ))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t ))) (PreH11 : (((@Zlength Z) (counts)) = 3005)) (PreH12 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))) -> (In q ps )))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  “ (m <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 3000) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= n) ”
  &&  “ forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a)) ”
  &&  “ (p <= m) ”
  &&  “ (m <= (n + p )) ”
  &&  “ (1 <= t) ”
  &&  “ (m = (p * t )) ”
  &&  “ (((@Zlength Z) (counts)) = 3005) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))) -> (In q ps ))))) ”
  &&  (((( &( "ndiv" ) ) + (m * sizeof(INT)))) # Int  |-> (Znth m counts 0))
  **  (IntArray.missing_i ( &( "ndiv" ) ) m 0 3005 counts )
.

Definition solver_partial_solve_wit_3 :=
forall (n: Z) (counts: (@list Z)) (t: Z) (p: Z) (m: Z)  (PreH1 : (m <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p ))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t ))) (PreH11 : (((@Zlength Z) (counts)) = 3005)) (PreH12 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))) -> (In q ps )))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  “ (m <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 3000) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= n) ”
  &&  “ forall (a : Z), forall (b : Z), (((2 <= a) /\ (p = (a * b ))) -> (p <= a)) ”
  &&  “ (p <= m) ”
  &&  “ (m <= (n + p )) ”
  &&  “ (1 <= t) ”
  &&  “ (m = (p * t )) ”
  &&  “ (((@Zlength Z) (counts)) = 3005) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (p - 1 ))) /\ exists (ps : (@list Z)), ((((((@Zlength Z) (ps)) = (Znth x counts 0)) /\ (NoDup ps )) /\ forall (q : Z), ((In q ps ) -> ((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))))) /\ forall (q : Z), (((((2 <= q) /\ forall (a : Z), forall (b : Z), (((2 <= a) /\ (q = (a * b ))) -> (q <= a))) /\ exists (k : Z), ((1 <= k) /\ (x = (q * k )))) /\ ((q < p) \/ ((q = p) /\ (x < m)))) -> (In q ps ))))) ”
  &&  (((( &( "ndiv" ) ) + (m * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "ndiv" ) ) m 0 3005 counts )
.

Definition solver_partial_solve_wit_4 :=
forall (n: Z) (counts: (@list Z)) (v: Z) (cnt: Z)  (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (1 <= v)) (PreH5 : (v <= (n + 1 ))) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= (v - 1 ))) (PreH8 : (Spec (v - 1 ) cnt )) (PreH9 : (((@Zlength Z) (counts)) = 3005)) (PreH10 : forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x ))))))),
  (IntArray.full ( &( "ndiv" ) ) 3005 counts )
|--
  “ (v <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 3000) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= (n + 1 )) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= (v - 1 )) ”
  &&  “ (Spec (v - 1 ) cnt ) ”
  &&  “ (((@Zlength Z) (counts)) = 3005) ”
  &&  “ forall (x : Z), (((1 <= x) /\ (x <= n)) -> (((0 <= (Znth x counts 0)) /\ ((Znth x counts 0) <= (n - 1 ))) /\ ((((Znth x counts 0) = 2) /\ (AlmostPrime x )) \/ (((Znth x counts 0) <> 2) /\ ~((AlmostPrime x )))))) ”
  &&  (((( &( "ndiv" ) ) + (v * sizeof(INT)))) # Int  |-> (Znth v counts 0))
  **  (IntArray.missing_i ( &( "ndiv" ) ) v 0 3005 counts )
.

Module Type VC_Correct.


Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Axiom proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Axiom proof_of_solver_safety_wit_9 : solver_safety_wit_9.
Axiom proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Axiom proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Axiom proof_of_solver_safety_wit_14 : solver_safety_wit_14.
Axiom proof_of_solver_safety_wit_15 : solver_safety_wit_15.
Axiom proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.

End VC_Correct.
