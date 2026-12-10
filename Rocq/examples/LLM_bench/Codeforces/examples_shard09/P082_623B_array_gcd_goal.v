From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_lib.
Local Open Scope sac.

Module Specs.
Module solver.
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
End solver.
Module cost_for_prime.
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
End cost_for_prime.
Module add_factors.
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
End add_factors.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module cost_for_prime.
Definition default : Assertion :=
  func_ptr_spec ( &( "cost_for_prime" ) ) Specs.cost_for_prime.default.
End cost_for_prime.
Module add_factors.
Definition default : Assertion :=
  func_ptr_spec ( &( "add_factors" ) ) Specs.add_factors.default.
End add_factors.
End FnPtrSpec.

(*----- Function add_factors -----*)

Definition add_factors_safety_wit_1 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (v: Z) (primes: Z) (nprime: Z) (all: (@list Z))  (PreH1 : (((@Zlength Z) (all)) = 256)) (PreH2 : (((@sublist Z) (0) (k0) (all)) = pre)) (PreH3 : (v = v0)) (PreH4 : (1 <= v0)) (PreH5 : (v0 <= 1000000001)) (PreH6 : (0 <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Z) (pre)) = k0)),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  (Int64Array.full primes 256 all )
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((nprime) # Int  |-> k0)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition add_factors_safety_wit_2 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : (1 <= v0)) (PreH2 : (v0 <= 1000000001)) (PreH3 : (1 <= v)) (PreH4 : (v <= v0)) (PreH5 : (2 <= d)) (PreH6 : (d <= 31624)) (PreH7 : (0 <= k0)) (PreH8 : (k0 <= 200)) (PreH9 : (((@Zlength Z) (pre)) = k0)) (PreH10 : (0 <= ((@Zlength Z) (fs)))) (PreH11 : (((@Zlength Z) (fs)) <= 29)) (PreH12 : (((@Zlength Z) (all)) = 256)) (PreH13 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH14 : (AddFactorsScan v0 v d fs )),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ ((d * d ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (d * d )) ”
.

Definition add_factors_safety_wit_3 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((d * d ) <= v)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : (0 <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Z) (pre)) = k0)) (PreH11 : (0 <= ((@Zlength Z) (fs)))) (PreH12 : (((@Zlength Z) (fs)) <= 29)) (PreH13 : (((@Zlength Z) (all)) = 256)) (PreH14 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH15 : (AddFactorsScan v0 v d fs )),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ ((v <> (INT64_MIN)) \/ (d <> (-1))) ”
  &&  “ (d <> 0) ”
.

Definition add_factors_safety_wit_4 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((d * d ) <= v)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : (0 <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Z) (pre)) = k0)) (PreH11 : (0 <= ((@Zlength Z) (fs)))) (PreH12 : (((@Zlength Z) (fs)) <= 29)) (PreH13 : (((@Zlength Z) (all)) = 256)) (PreH14 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH15 : (AddFactorsScan v0 v d fs )),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition add_factors_safety_wit_5 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) = 0)) (PreH2 : ((d * d ) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (0 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 29)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsScan v0 v d fs )),
  (Int64Array.full primes 256 ((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (d) (all)) )
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
|--
  “ (((k0 + ((@Zlength Z) (fs)) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((k0 + ((@Zlength Z) (fs)) ) + 1 )) ”
.

Definition add_factors_safety_wit_6 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) = 0)) (PreH2 : ((d * d ) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (0 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 29)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsScan v0 v d fs )),
  (Int64Array.full primes 256 ((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (d) (all)) )
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition add_factors_safety_wit_7 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : (1 <= v0)) (PreH2 : (v0 <= 1000000001)) (PreH3 : (1 <= v)) (PreH4 : (v <= v0)) (PreH5 : (2 <= d)) (PreH6 : (d <= 31624)) (PreH7 : ((d * d ) <= v0)) (PreH8 : (0 <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Z) (pre)) = k0)) (PreH11 : (1 <= ((@Zlength Z) (fs)))) (PreH12 : (((@Zlength Z) (fs)) <= 30)) (PreH13 : (((@Zlength Z) (all)) = 256)) (PreH14 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH15 : (AddFactorsExtract v0 v d fs )) (PreH16 : (AddFactorsScan v0 v d fs )),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ ((v <> (INT64_MIN)) \/ (d <> (-1))) ”
  &&  “ (d <> 0) ”
.

Definition add_factors_safety_wit_8 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : (1 <= v0)) (PreH2 : (v0 <= 1000000001)) (PreH3 : (1 <= v)) (PreH4 : (v <= v0)) (PreH5 : (2 <= d)) (PreH6 : (d <= 31624)) (PreH7 : ((d * d ) <= v0)) (PreH8 : (0 <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Z) (pre)) = k0)) (PreH11 : (1 <= ((@Zlength Z) (fs)))) (PreH12 : (((@Zlength Z) (fs)) <= 30)) (PreH13 : (((@Zlength Z) (all)) = 256)) (PreH14 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH15 : (AddFactorsExtract v0 v d fs )) (PreH16 : ((v % ( d ) ) = 0)),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ ((v <> (INT64_MIN)) \/ (d <> (-1))) ”
  &&  “ (d <> 0) ”
.

Definition add_factors_safety_wit_9 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : (1 <= v0)) (PreH2 : (v0 <= 1000000001)) (PreH3 : (1 <= v)) (PreH4 : (v <= v0)) (PreH5 : (2 <= d)) (PreH6 : (d <= 31624)) (PreH7 : ((d * d ) <= v0)) (PreH8 : (0 <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Z) (pre)) = k0)) (PreH11 : (1 <= ((@Zlength Z) (fs)))) (PreH12 : (((@Zlength Z) (fs)) <= 30)) (PreH13 : (((@Zlength Z) (all)) = 256)) (PreH14 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH15 : (AddFactorsExtract v0 v d fs )) (PreH16 : ((v % ( d ) ) = 0)),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition add_factors_safety_wit_10 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : (1 <= v0)) (PreH2 : (v0 <= 1000000001)) (PreH3 : (1 <= v)) (PreH4 : (v <= v0)) (PreH5 : (2 <= d)) (PreH6 : (d <= 31624)) (PreH7 : ((d * d ) <= v0)) (PreH8 : (0 <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Z) (pre)) = k0)) (PreH11 : (1 <= ((@Zlength Z) (fs)))) (PreH12 : (((@Zlength Z) (fs)) <= 30)) (PreH13 : (((@Zlength Z) (all)) = 256)) (PreH14 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH15 : (AddFactorsExtract v0 v d fs )) (PreH16 : (AddFactorsScan v0 v d fs )),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition add_factors_safety_wit_11 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) <> 0)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d ) <= v0)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 30)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsExtract v0 v d fs )) (PreH17 : ((v % ( d ) ) = 0)),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ False ”
.

Definition add_factors_safety_wit_12 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) = 0)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d ) <= v0)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 30)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsExtract v0 v d fs )) (PreH17 : ((v % ( d ) ) = 0)),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ ((v <> (INT64_MIN)) \/ (d <> (-1))) ”
  &&  “ (d <> 0) ”
.

Definition add_factors_safety_wit_13 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) = 0)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d ) <= v0)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 30)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsExtract v0 v d fs )) (PreH17 : (AddFactorsScan v0 v d fs )),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ ((v <> (INT64_MIN)) \/ (d <> (-1))) ”
  &&  “ (d <> 0) ”
.

Definition add_factors_safety_wit_14 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) <> 0)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d ) <= v0)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 30)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsExtract v0 v d fs )) (PreH17 : (AddFactorsScan v0 v d fs )),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ ((d + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (d + 1 )) ”
.

Definition add_factors_safety_wit_15 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) <> 0)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d ) <= v0)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 30)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsExtract v0 v d fs )) (PreH17 : (AddFactorsScan v0 v d fs )),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition add_factors_safety_wit_16 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (0 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 29)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsScan v0 v d fs )),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ ((d + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (d + 1 )) ”
.

Definition add_factors_safety_wit_17 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (0 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 29)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsScan v0 v d fs )),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition add_factors_safety_wit_18 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z)  (PreH1 : (1 <= v0)) (PreH2 : (v0 <= 1000000001)) (PreH3 : (1 <= v)) (PreH4 : (v <= v0)) (PreH5 : (0 <= k0)) (PreH6 : (k0 <= 200)) (PreH7 : (((@Zlength Z) (pre)) = k0)) (PreH8 : (0 <= ((@Zlength Z) (fs)))) (PreH9 : (((@Zlength Z) (fs)) <= 29)) (PreH10 : (((@Zlength Z) (all)) = 256)) (PreH11 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH12 : (AddFactorsResidual v0 v fs )),
  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition add_factors_safety_wit_19 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z)  (PreH1 : (v > 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (0 <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Z) (pre)) = k0)) (PreH9 : (0 <= ((@Zlength Z) (fs)))) (PreH10 : (((@Zlength Z) (fs)) <= 29)) (PreH11 : (((@Zlength Z) (all)) = 256)) (PreH12 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH13 : (AddFactorsResidual v0 v fs )),
  (Int64Array.full primes 256 ((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (v) (all)) )
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
|--
  “ (((k0 + ((@Zlength Z) (fs)) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((k0 + ((@Zlength Z) (fs)) ) + 1 )) ”
.

Definition add_factors_safety_wit_20 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z)  (PreH1 : (v > 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (0 <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Z) (pre)) = k0)) (PreH9 : (0 <= ((@Zlength Z) (fs)))) (PreH10 : (((@Zlength Z) (fs)) <= 29)) (PreH11 : (((@Zlength Z) (all)) = 256)) (PreH12 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH13 : (AddFactorsResidual v0 v fs )),
  (Int64Array.full primes 256 ((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (v) (all)) )
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition add_factors_entail_wit_1 :=
(
forall (v0: Z) (k0: Z) (pre: (@list Z)) (v: Z) (primes: Z) (nprime: Z) (all: (@list Z))  (PreH1 : (((@Zlength Z) (all)) = 256)) (PreH2 : (((@sublist Z) (0) (k0) (all)) = pre)) (PreH3 : (v = v0)) (PreH4 : (1 <= v0)) (PreH5 : (v0 <= 1000000001)) (PreH6 : (0 <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Z) (pre)) = k0)),
  (Int64Array.full primes 256 all )
  **  ((nprime) # Int  |-> k0)
|--
  EX (fs: (@list Z))  (all_2: (@list Z)) ,
  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= v0) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= 31624) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (0 <= ((@Zlength Z) (fs))) ”
  &&  “ (((@Zlength Z) (fs)) <= 29) ”
  &&  “ (((@Zlength Z) (all_2)) = 256) ”
  &&  “ (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all_2)) = ((@app Z) (pre) (fs))) ”
  &&  “ (AddFactorsScan v0 v 2 fs ) ”
  &&  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all_2 )
) \/
(
forall (v0: Z) (k0: Z) (pre: (@list Z)) (v: Z) (all: (@list Z))  (PreH1 : (((@Zlength Z) (all)) = 256)) (PreH2 : (((@sublist Z) (0) (k0) (all)) = pre)) (PreH3 : (v = v0)) (PreH4 : (1 <= v0)) (PreH5 : (v0 <= 1000000001)) (PreH6 : (0 <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Z) (pre)) = k0)),
  TT && emp 
|--
  EX (fs: (@list Z)) ,
  “ (((@Zlength Z) (pre)) = (((@Zlength Z) (pre)) + ((@Zlength Z) (fs)) )) ”
  &&  “ (v0 <= v0) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= 31624) ”
  &&  “ (0 <= ((@Zlength Z) (fs))) ”
  &&  “ (((@Zlength Z) (fs)) <= 29) ”
  &&  “ (((@sublist Z) (0) ((((@Zlength Z) (pre)) + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (((@sublist Z) (0) (((@Zlength Z) (pre))) (all))) (fs))) ”
  &&  “ (AddFactorsScan v0 v0 2 fs ) ”
  &&  emp
).

Definition add_factors_entail_wit_2 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) = 0)) (PreH2 : ((d * d ) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (0 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 29)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsScan v0 v d fs )),
  (Int64Array.full primes 256 ((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (d) (all)) )
  **  ((nprime) # Int  |-> ((k0 + ((@Zlength Z) (fs)) ) + 1 ))
|--
  (EX (fs_2: (@list Z))  (all_2: (@list Z)) ,
  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= v0) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= 31624) ”
  &&  “ ((d * d ) <= v0) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (1 <= ((@Zlength Z) (fs_2))) ”
  &&  “ (((@Zlength Z) (fs_2)) <= 30) ”
  &&  “ (((@Zlength Z) (all_2)) = 256) ”
  &&  “ (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs_2)) )) (all_2)) = ((@app Z) (pre) (fs_2))) ”
  &&  “ (AddFactorsExtract v0 v d fs_2 ) ”
  &&  “ ((v % ( d ) ) = 0) ”
  &&  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs_2)) ))
  **  (Int64Array.full primes 256 all_2 ))
  ||
  (EX (fs_2: (@list Z))  (all_2: (@list Z)) ,
  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= v0) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= 31624) ”
  &&  “ ((d * d ) <= v0) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (1 <= ((@Zlength Z) (fs_2))) ”
  &&  “ (((@Zlength Z) (fs_2)) <= 30) ”
  &&  “ (((@Zlength Z) (all_2)) = 256) ”
  &&  “ (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs_2)) )) (all_2)) = ((@app Z) (pre) (fs_2))) ”
  &&  “ (AddFactorsExtract v0 v d fs_2 ) ”
  &&  “ (AddFactorsScan v0 v d fs_2 ) ”
  &&  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs_2)) ))
  **  (Int64Array.full primes 256 all_2 ))
.

Definition add_factors_entail_wit_3_1 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) = 0)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d ) <= v0)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 30)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsExtract v0 v d fs )) (PreH17 : ((v % ( d ) ) = 0)),
  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  (EX (fs_2: (@list Z))  (all_2: (@list Z)) ,
  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (1 <= (v ÷ d )) ”
  &&  “ ((v ÷ d ) <= v0) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= 31624) ”
  &&  “ ((d * d ) <= v0) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (1 <= ((@Zlength Z) (fs_2))) ”
  &&  “ (((@Zlength Z) (fs_2)) <= 30) ”
  &&  “ (((@Zlength Z) (all_2)) = 256) ”
  &&  “ (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs_2)) )) (all_2)) = ((@app Z) (pre) (fs_2))) ”
  &&  “ (AddFactorsExtract v0 (v ÷ d ) d fs_2 ) ”
  &&  “ (((v ÷ d ) % ( d ) ) = 0) ”
  &&  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs_2)) ))
  **  (Int64Array.full primes 256 all_2 ))
  ||
  (EX (fs_2: (@list Z))  (all_2: (@list Z)) ,
  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (1 <= (v ÷ d )) ”
  &&  “ ((v ÷ d ) <= v0) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= 31624) ”
  &&  “ ((d * d ) <= v0) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (1 <= ((@Zlength Z) (fs_2))) ”
  &&  “ (((@Zlength Z) (fs_2)) <= 30) ”
  &&  “ (((@Zlength Z) (all_2)) = 256) ”
  &&  “ (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs_2)) )) (all_2)) = ((@app Z) (pre) (fs_2))) ”
  &&  “ (AddFactorsExtract v0 (v ÷ d ) d fs_2 ) ”
  &&  “ (AddFactorsScan v0 (v ÷ d ) d fs_2 ) ”
  &&  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs_2)) ))
  **  (Int64Array.full primes 256 all_2 ))
.

Definition add_factors_entail_wit_3_2 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) = 0)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d ) <= v0)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 30)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsExtract v0 v d fs )) (PreH17 : (AddFactorsScan v0 v d fs )),
  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  (EX (fs_2: (@list Z))  (all_2: (@list Z)) ,
  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (1 <= (v ÷ d )) ”
  &&  “ ((v ÷ d ) <= v0) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= 31624) ”
  &&  “ ((d * d ) <= v0) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (1 <= ((@Zlength Z) (fs_2))) ”
  &&  “ (((@Zlength Z) (fs_2)) <= 30) ”
  &&  “ (((@Zlength Z) (all_2)) = 256) ”
  &&  “ (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs_2)) )) (all_2)) = ((@app Z) (pre) (fs_2))) ”
  &&  “ (AddFactorsExtract v0 (v ÷ d ) d fs_2 ) ”
  &&  “ (((v ÷ d ) % ( d ) ) = 0) ”
  &&  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs_2)) ))
  **  (Int64Array.full primes 256 all_2 ))
  ||
  (EX (fs_2: (@list Z))  (all_2: (@list Z)) ,
  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (1 <= (v ÷ d )) ”
  &&  “ ((v ÷ d ) <= v0) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= 31624) ”
  &&  “ ((d * d ) <= v0) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (1 <= ((@Zlength Z) (fs_2))) ”
  &&  “ (((@Zlength Z) (fs_2)) <= 30) ”
  &&  “ (((@Zlength Z) (all_2)) = 256) ”
  &&  “ (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs_2)) )) (all_2)) = ((@app Z) (pre) (fs_2))) ”
  &&  “ (AddFactorsExtract v0 (v ÷ d ) d fs_2 ) ”
  &&  “ (AddFactorsScan v0 (v ÷ d ) d fs_2 ) ”
  &&  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs_2)) ))
  **  (Int64Array.full primes 256 all_2 ))
.

Definition add_factors_entail_wit_4 :=
(
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((d * d ) > v)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : (0 <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Z) (pre)) = k0)) (PreH11 : (0 <= ((@Zlength Z) (fs)))) (PreH12 : (((@Zlength Z) (fs)) <= 29)) (PreH13 : (((@Zlength Z) (all)) = 256)) (PreH14 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH15 : (AddFactorsScan v0 v d fs )),
  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  EX (fs_2: (@list Z))  (all_2: (@list Z)) ,
  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= v0) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (0 <= ((@Zlength Z) (fs_2))) ”
  &&  “ (((@Zlength Z) (fs_2)) <= 29) ”
  &&  “ (((@Zlength Z) (all_2)) = 256) ”
  &&  “ (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs_2)) )) (all_2)) = ((@app Z) (pre) (fs_2))) ”
  &&  “ (AddFactorsResidual v0 v fs_2 ) ”
  &&  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs_2)) ))
  **  (Int64Array.full primes 256 all_2 )
) \/
(
forall (v0: Z) (k0: Z) (pre: (@list Z)) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((d * d ) > v)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : (0 <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Z) (pre)) = k0)) (PreH11 : (0 <= ((@Zlength Z) (fs)))) (PreH12 : (((@Zlength Z) (fs)) <= 29)) (PreH13 : (((@Zlength Z) (all)) = 256)) (PreH14 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH15 : (AddFactorsScan v0 v d fs )),
  TT && emp 
|--
  “ (AddFactorsResidual v0 v fs ) ”
  &&  emp
).

Definition add_factors_entail_wit_4_split_goal_1 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((d * d ) > v)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : (0 <= k0)) (PreH9 : (k0 <= 200)) (PreH10 : (((@Zlength Z) (pre)) = k0)) (PreH11 : (0 <= ((@Zlength Z) (fs)))) (PreH12 : (((@Zlength Z) (fs)) <= 29)) (PreH13 : (((@Zlength Z) (all)) = 256)) (PreH14 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH15 : (AddFactorsScan v0 v d fs )),
  (AddFactorsResidual v0 v fs )
.

Definition add_factors_entail_wit_5_1 :=
(
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) <> 0)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d ) <= v0)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 30)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsExtract v0 v d fs )) (PreH17 : (AddFactorsScan v0 v d fs )),
  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  EX (fs_2: (@list Z))  (all_2: (@list Z)) ,
  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= v0) ”
  &&  “ (2 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= 31624) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (0 <= ((@Zlength Z) (fs_2))) ”
  &&  “ (((@Zlength Z) (fs_2)) <= 29) ”
  &&  “ (((@Zlength Z) (all_2)) = 256) ”
  &&  “ (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs_2)) )) (all_2)) = ((@app Z) (pre) (fs_2))) ”
  &&  “ (AddFactorsScan v0 v (d + 1 ) fs_2 ) ”
  &&  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs_2)) ))
  **  (Int64Array.full primes 256 all_2 )
) \/
(
forall (v0: Z) (k0: Z) (pre: (@list Z)) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) <> 0)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d ) <= v0)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 30)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsExtract v0 v d fs )) (PreH17 : (AddFactorsScan v0 v d fs )),
  TT && emp 
|--
  “ (AddFactorsScan v0 v (d + 1 ) fs ) ”
  &&  “ (((@Zlength Z) (fs)) <= 29) ”
  &&  emp
).

Definition add_factors_entail_wit_5_1_split_goal_1 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) <> 0)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d ) <= v0)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 30)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsExtract v0 v d fs )) (PreH17 : (AddFactorsScan v0 v d fs )),
  (AddFactorsScan v0 v (d + 1 ) fs )
.

Definition add_factors_entail_wit_5_1_split_goal_2 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) <> 0)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (2 <= d)) (PreH7 : (d <= 31624)) (PreH8 : ((d * d ) <= v0)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (1 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 30)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsExtract v0 v d fs )) (PreH17 : (AddFactorsScan v0 v d fs )),
  (((@Zlength Z) (fs)) <= 29)
.

Definition add_factors_entail_wit_5_2 :=
(
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (0 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 29)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsScan v0 v d fs )),
  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  EX (fs_2: (@list Z))  (all_2: (@list Z)) ,
  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= v0) ”
  &&  “ (2 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= 31624) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (0 <= ((@Zlength Z) (fs_2))) ”
  &&  “ (((@Zlength Z) (fs_2)) <= 29) ”
  &&  “ (((@Zlength Z) (all_2)) = 256) ”
  &&  “ (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs_2)) )) (all_2)) = ((@app Z) (pre) (fs_2))) ”
  &&  “ (AddFactorsScan v0 v (d + 1 ) fs_2 ) ”
  &&  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs_2)) ))
  **  (Int64Array.full primes 256 all_2 )
) \/
(
forall (v0: Z) (k0: Z) (pre: (@list Z)) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (0 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 29)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsScan v0 v d fs )),
  TT && emp 
|--
  “ (AddFactorsScan v0 v (d + 1 ) fs ) ”
  &&  emp
).

Definition add_factors_entail_wit_5_2_split_goal_1 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (0 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 29)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsScan v0 v d fs )),
  (AddFactorsScan v0 v (d + 1 ) fs )
.

Definition add_factors_return_wit_1 :=
(
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z)  (PreH1 : (v > 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (0 <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Z) (pre)) = k0)) (PreH9 : (0 <= ((@Zlength Z) (fs)))) (PreH10 : (((@Zlength Z) (fs)) <= 29)) (PreH11 : (((@Zlength Z) (all)) = 256)) (PreH12 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH13 : (AddFactorsResidual v0 v fs )),
  ((nprime) # Int  |-> ((k0 + ((@Zlength Z) (fs)) ) + 1 ))
  **  (Int64Array.seg primes 0 ((k0 + ((@Zlength Z) (fs)) ) + 1 ) ((@sublist Z) (0) (((k0 + ((@Zlength Z) (fs)) ) + 1 )) (((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (v) (all)))) )
  **  (Int64Array.seg_shape primes ((k0 + ((@Zlength Z) (fs)) ) + 1 ) 256 )
|--
  EX (fs_2: (@list Z)) ,
  “ (AddFactorsResult v0 fs_2 ) ”
  &&  “ (0 <= ((@Zlength Z) (fs_2))) ”
  &&  “ (((@Zlength Z) (fs_2)) <= 30) ”
  &&  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs_2)) ))
  **  (Int64Array.seg primes 0 (k0 + ((@Zlength Z) (fs_2)) ) ((@app Z) (pre) (fs_2)) )
  **  (Int64Array.seg_shape primes (k0 + ((@Zlength Z) (fs_2)) ) 256 )
) \/
(
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z)  (PreH1 : (v > 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (0 <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Z) (pre)) = k0)) (PreH9 : (0 <= ((@Zlength Z) (fs)))) (PreH10 : (((@Zlength Z) (fs)) <= 29)) (PreH11 : (((@Zlength Z) (all)) = 256)) (PreH12 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH13 : (AddFactorsResidual v0 v fs )),
  (Int64Array.seg primes 0 ((k0 + ((@Zlength Z) (fs)) ) + 1 ) ((@sublist Z) (0) (((k0 + ((@Zlength Z) (fs)) ) + 1 )) (((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (v) (all)))) )
  **  (Int64Array.seg_shape primes ((k0 + ((@Zlength Z) (fs)) ) + 1 ) 256 )
|--
  EX (fs_2: (@list Z)) ,
  “ (((k0 + ((@Zlength Z) (fs)) ) + 1 ) = (k0 + ((@Zlength Z) (fs_2)) )) ”
  &&  “ (AddFactorsResult v0 fs_2 ) ”
  &&  “ (0 <= ((@Zlength Z) (fs_2))) ”
  &&  “ (((@Zlength Z) (fs_2)) <= 30) ”
  &&  (Int64Array.seg primes 0 (k0 + ((@Zlength Z) (fs_2)) ) ((@app Z) (pre) (fs_2)) )
  **  (Int64Array.seg_shape primes (k0 + ((@Zlength Z) (fs_2)) ) 256 )
).

Definition add_factors_return_wit_2 :=
(
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z)  (PreH1 : (v <= 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (0 <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Z) (pre)) = k0)) (PreH9 : (0 <= ((@Zlength Z) (fs)))) (PreH10 : (((@Zlength Z) (fs)) <= 29)) (PreH11 : (((@Zlength Z) (all)) = 256)) (PreH12 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH13 : (AddFactorsResidual v0 v fs )),
  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.seg primes 0 (k0 + ((@Zlength Z) (fs)) ) ((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) )
  **  (Int64Array.seg_shape primes (k0 + ((@Zlength Z) (fs)) ) 256 )
|--
  EX (fs_2: (@list Z)) ,
  “ (AddFactorsResult v0 fs_2 ) ”
  &&  “ (0 <= ((@Zlength Z) (fs_2))) ”
  &&  “ (((@Zlength Z) (fs_2)) <= 30) ”
  &&  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs_2)) ))
  **  (Int64Array.seg primes 0 (k0 + ((@Zlength Z) (fs_2)) ) ((@app Z) (pre) (fs_2)) )
  **  (Int64Array.seg_shape primes (k0 + ((@Zlength Z) (fs_2)) ) 256 )
) \/
(
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z)  (PreH1 : (v <= 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (0 <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Z) (pre)) = k0)) (PreH9 : (0 <= ((@Zlength Z) (fs)))) (PreH10 : (((@Zlength Z) (fs)) <= 29)) (PreH11 : (((@Zlength Z) (all)) = 256)) (PreH12 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH13 : (AddFactorsResidual v0 v fs )),
  (Int64Array.seg primes 0 (k0 + ((@Zlength Z) (fs)) ) ((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) )
  **  (Int64Array.seg_shape primes (k0 + ((@Zlength Z) (fs)) ) 256 )
|--
  EX (fs_2: (@list Z)) ,
  “ ((k0 + ((@Zlength Z) (fs)) ) = (k0 + ((@Zlength Z) (fs_2)) )) ”
  &&  “ (AddFactorsResult v0 fs_2 ) ”
  &&  “ (0 <= ((@Zlength Z) (fs_2))) ”
  &&  “ (((@Zlength Z) (fs_2)) <= 30) ”
  &&  (Int64Array.seg primes 0 (k0 + ((@Zlength Z) (fs_2)) ) ((@app Z) (pre) (fs_2)) )
  **  (Int64Array.seg_shape primes (k0 + ((@Zlength Z) (fs_2)) ) 256 )
).

Definition add_factors_partial_solve_wit_1 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (v: Z) (primes: Z) (nprime: Z)  (PreH1 : (v = v0)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (0 <= k0)) (PreH5 : (k0 <= 200)) (PreH6 : (((@Zlength Z) (pre)) = k0)),
  ((nprime) # Int  |-> k0)
  **  (Int64Array.seg primes 0 k0 pre )
  **  (Int64Array.seg_shape primes k0 256 )
|--
  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (v = v0) ”
  &&  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  (Int64Array.seg primes 0 k0 pre )
  **  (Int64Array.seg_shape primes k0 256 )
  **  ((nprime) # Int  |-> k0)
.

Definition add_factors_partial_solve_wit_2 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z) (d: Z)  (PreH1 : ((v % ( d ) ) = 0)) (PreH2 : ((d * d ) <= v)) (PreH3 : (1 <= v0)) (PreH4 : (v0 <= 1000000001)) (PreH5 : (1 <= v)) (PreH6 : (v <= v0)) (PreH7 : (2 <= d)) (PreH8 : (d <= 31624)) (PreH9 : (0 <= k0)) (PreH10 : (k0 <= 200)) (PreH11 : (((@Zlength Z) (pre)) = k0)) (PreH12 : (0 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 29)) (PreH14 : (((@Zlength Z) (all)) = 256)) (PreH15 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH16 : (AddFactorsScan v0 v d fs )),
  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ ((v % ( d ) ) = 0) ”
  &&  “ ((d * d ) <= v) ”
  &&  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= v0) ”
  &&  “ (2 <= d) ”
  &&  “ (d <= 31624) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (0 <= ((@Zlength Z) (fs))) ”
  &&  “ (((@Zlength Z) (fs)) <= 29) ”
  &&  “ (((@Zlength Z) (all)) = 256) ”
  &&  “ (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs))) ”
  &&  “ (AddFactorsScan v0 v d fs ) ”
  &&  (((primes + ((k0 + ((@Zlength Z) (fs)) ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i primes (k0 + ((@Zlength Z) (fs)) ) 0 256 all )
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
.

Definition add_factors_partial_solve_wit_3 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z)  (PreH1 : (v > 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (0 <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Z) (pre)) = k0)) (PreH9 : (0 <= ((@Zlength Z) (fs)))) (PreH10 : (((@Zlength Z) (fs)) <= 29)) (PreH11 : (((@Zlength Z) (all)) = 256)) (PreH12 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH13 : (AddFactorsResidual v0 v fs )),
  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ (v > 1) ”
  &&  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= v0) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (0 <= ((@Zlength Z) (fs))) ”
  &&  “ (((@Zlength Z) (fs)) <= 29) ”
  &&  “ (((@Zlength Z) (all)) = 256) ”
  &&  “ (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs))) ”
  &&  “ (AddFactorsResidual v0 v fs ) ”
  &&  (((primes + ((k0 + ((@Zlength Z) (fs)) ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i primes (k0 + ((@Zlength Z) (fs)) ) 0 256 all )
  **  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
.

Definition add_factors_partial_solve_wit_4 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z)  (PreH1 : (v <= 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (0 <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Z) (pre)) = k0)) (PreH9 : (0 <= ((@Zlength Z) (fs)))) (PreH10 : (((@Zlength Z) (fs)) <= 29)) (PreH11 : (((@Zlength Z) (all)) = 256)) (PreH12 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH13 : (AddFactorsResidual v0 v fs )),
  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
|--
  “ (0 <= (k0 + ((@Zlength Z) (fs)) )) ”
  &&  “ ((k0 + ((@Zlength Z) (fs)) ) <= 256) ”
  &&  “ (((@Zlength Z) (all)) = 256) ”
  &&  “ (v <= 1) ”
  &&  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= v0) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (0 <= ((@Zlength Z) (fs))) ”
  &&  “ (((@Zlength Z) (fs)) <= 29) ”
  &&  “ (((@Zlength Z) (all)) = 256) ”
  &&  “ (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs))) ”
  &&  “ (AddFactorsResidual v0 v fs ) ”
  &&  ((nprime) # Int  |-> (k0 + ((@Zlength Z) (fs)) ))
  **  (Int64Array.full primes 256 all )
.

Definition add_factors_partial_solve_wit_5_pure :=
(
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z)  (PreH1 : (v > 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (0 <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Z) (pre)) = k0)) (PreH9 : (0 <= ((@Zlength Z) (fs)))) (PreH10 : (((@Zlength Z) (fs)) <= 29)) (PreH11 : (((@Zlength Z) (all)) = 256)) (PreH12 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH13 : (AddFactorsResidual v0 v fs )),
  (Int64Array.full primes 256 ((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (v) (all)) )
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((nprime) # Int  |-> ((k0 + ((@Zlength Z) (fs)) ) + 1 ))
|--
  “ (((@Zlength Z) (((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (v) (all)))) = 256) ”
) \/
(
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z)  (PreH1 : (v <= INT64_MAX)) (PreH2 : (v >= INT64_MIN)) (PreH3 : (((k0 + ((@Zlength Z) (fs)) ) + 1 ) <= INT_MAX)) (PreH4 : (((k0 + ((@Zlength Z) (fs)) ) + 1 ) >= INT_MIN)) (PreH5 : (v > 1)) (PreH6 : (1 <= v0)) (PreH7 : (v0 <= 1000000001)) (PreH8 : (1 <= v)) (PreH9 : (v <= v0)) (PreH10 : (0 <= k0)) (PreH11 : (k0 <= 200)) (PreH12 : (((@Zlength Z) (pre)) = k0)) (PreH13 : (0 <= ((@Zlength Z) (fs)))) (PreH14 : (((@Zlength Z) (fs)) <= 29)) (PreH15 : (((@Zlength Z) (all)) = 256)) (PreH16 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH17 : (AddFactorsResidual v0 v fs )),
  (Int64Array.full primes 256 ((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (v) (all)) )
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((nprime) # Int  |-> ((k0 + ((@Zlength Z) (fs)) ) + 1 ))
|--
  “ (((@Zlength Z) (((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (v) (all)))) = 256) ”
).

Definition add_factors_partial_solve_wit_5_pure_split_goal_1 :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z)  (PreH1 : (v <= INT64_MAX)) (PreH2 : (v >= INT64_MIN)) (PreH3 : (((k0 + ((@Zlength Z) (fs)) ) + 1 ) <= INT_MAX)) (PreH4 : (((k0 + ((@Zlength Z) (fs)) ) + 1 ) >= INT_MIN)) (PreH5 : (v > 1)) (PreH6 : (1 <= v0)) (PreH7 : (v0 <= 1000000001)) (PreH8 : (1 <= v)) (PreH9 : (v <= v0)) (PreH10 : (0 <= k0)) (PreH11 : (k0 <= 200)) (PreH12 : (((@Zlength Z) (pre)) = k0)) (PreH13 : (0 <= ((@Zlength Z) (fs)))) (PreH14 : (((@Zlength Z) (fs)) <= 29)) (PreH15 : (((@Zlength Z) (all)) = 256)) (PreH16 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH17 : (AddFactorsResidual v0 v fs )),
  (Int64Array.full primes 256 ((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (v) (all)) )
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Ptr  |-> nprime)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((nprime) # Int  |-> ((k0 + ((@Zlength Z) (fs)) ) + 1 ))
|--
  “ (((@Zlength Z) (((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (v) (all)))) = 256) ”
.

Definition add_factors_partial_solve_wit_5_aux :=
forall (v0: Z) (k0: Z) (pre: (@list Z)) (primes: Z) (nprime: Z) (fs: (@list Z)) (all: (@list Z)) (v: Z)  (PreH1 : (v > 1)) (PreH2 : (1 <= v0)) (PreH3 : (v0 <= 1000000001)) (PreH4 : (1 <= v)) (PreH5 : (v <= v0)) (PreH6 : (0 <= k0)) (PreH7 : (k0 <= 200)) (PreH8 : (((@Zlength Z) (pre)) = k0)) (PreH9 : (0 <= ((@Zlength Z) (fs)))) (PreH10 : (((@Zlength Z) (fs)) <= 29)) (PreH11 : (((@Zlength Z) (all)) = 256)) (PreH12 : (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs)))) (PreH13 : (AddFactorsResidual v0 v fs )),
  (Int64Array.full primes 256 ((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (v) (all)) )
  **  ((nprime) # Int  |-> ((k0 + ((@Zlength Z) (fs)) ) + 1 ))
|--
  “ (0 <= ((k0 + ((@Zlength Z) (fs)) ) + 1 )) ”
  &&  “ (((k0 + ((@Zlength Z) (fs)) ) + 1 ) <= 256) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (v) (all)))) = 256) ”
  &&  “ (v > 1) ”
  &&  “ (1 <= v0) ”
  &&  “ (v0 <= 1000000001) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= v0) ”
  &&  “ (0 <= k0) ”
  &&  “ (k0 <= 200) ”
  &&  “ (((@Zlength Z) (pre)) = k0) ”
  &&  “ (0 <= ((@Zlength Z) (fs))) ”
  &&  “ (((@Zlength Z) (fs)) <= 29) ”
  &&  “ (((@Zlength Z) (all)) = 256) ”
  &&  “ (((@sublist Z) (0) ((k0 + ((@Zlength Z) (fs)) )) (all)) = ((@app Z) (pre) (fs))) ”
  &&  “ (AddFactorsResidual v0 v fs ) ”
  &&  ((nprime) # Int  |-> ((k0 + ((@Zlength Z) (fs)) ) + 1 ))
  **  (Int64Array.full primes 256 ((@replace_Znth Z) ((k0 + ((@Zlength Z) (fs)) )) (v) (all)) )
.

Definition add_factors_partial_solve_wit_5 := add_factors_partial_solve_wit_5_pure -> add_factors_partial_solve_wit_5_aux.

Definition add_factors_which_implies_wit_1 :=
(
forall (k0: Z) (pre: (@list Z)) (primes: Z)  (PreH1 : (0 <= k0)) (PreH2 : (k0 <= 200)) (PreH3 : (((@Zlength Z) (pre)) = k0)),
  (Int64Array.seg primes 0 k0 pre )
  **  (Int64Array.seg_shape primes k0 256 )
|--
  EX (all: (@list Z)) ,
  “ (((@Zlength Z) (all)) = 256) ”
  &&  “ (((@sublist Z) (0) (k0) (all)) = pre) ”
  &&  (Int64Array.full primes 256 all )
) \/
(
forall (k0: Z) (pre: (@list Z)) (primes: Z)  (PreH1 : (0 <= k0)) (PreH2 : (k0 <= 200)) (PreH3 : (((@Zlength Z) (pre)) = k0)),
  (Int64Array.seg primes 0 k0 pre )
  **  (Int64Array.seg_shape primes k0 256 )
|--
  EX (all: (@list Z)) ,
  “ (((@Zlength Z) (all)) = 256) ”
  &&  “ (((@sublist Z) (0) (k0) (all)) = pre) ”
  &&  (Int64Array.full primes 256 all )
).

Definition add_factors_which_implies_wit_2 :=
(
forall (all: (@list Z)) (m: Z) (nprime: Z) (primes: Z)  (PreH1 : (0 <= m)) (PreH2 : (m <= 256)) (PreH3 : (((@Zlength Z) (all)) = 256)),
  ((nprime) # Int  |-> m)
  **  (Int64Array.full primes 256 all )
|--
  ((nprime) # Int  |-> m)
  **  (Int64Array.seg primes 0 m ((@sublist Z) (0) (m) (all)) )
  **  (Int64Array.seg_shape primes m 256 )
) \/
(
forall (all: (@list Z)) (m: Z) (primes: Z)  (PreH1 : (0 <= m)) (PreH2 : (m <= 256)) (PreH3 : (((@Zlength Z) (all)) = 256)),
  (Int64Array.full primes 256 all )
|--
  (Int64Array.seg primes 0 m ((@sublist Z) (0) (m) (all)) )
  **  (Int64Array.seg_shape primes m 256 )
).

Definition add_factors_which_implies_wit_2_split_goal_spatial :=
forall (all: (@list Z)) (m: Z) (primes: Z)  (PreH1 : (0 <= m)) (PreH2 : (m <= 256)) (PreH3 : (((@Zlength Z) (all)) = 256)),
  (Int64Array.full primes 256 all )
|--
  (Int64Array.seg primes 0 m ((@sublist Z) (0) (m) (all)) )
  **  (Int64Array.seg_shape primes m 256 )
.

(*----- Function cost_for_prime -----*)

Definition cost_for_prime_safety_wit_1 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (2 <= p)),
  ((( &( "after" ) )) # Int64  |->_)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "cutFresh" ) )) # Int64  |-> 0)
  **  ((( &( "keep" ) )) # Int64  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_2 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (2 <= p)),
  ((( &( "after" ) )) # Int64  |->_)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "cutFresh" ) )) # Int64  |-> 0)
  **  ((( &( "keep" ) )) # Int64  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_3 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (2 <= p)),
  ((( &( "after" ) )) # Int64  |->_)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "cutFresh" ) )) # Int64  |-> 0)
  **  ((( &( "keep" ) )) # Int64  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_4 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (2 <= p)),
  ((( &( "cutAfterKeep" ) )) # Int64  |->_)
  **  ((( &( "cutFresh" ) )) # Int64  |-> 0)
  **  ((( &( "keep" ) )) # Int64  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_5 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (2 <= p)),
  ((( &( "cutAfterKeep" ) )) # Int64  |->_)
  **  ((( &( "cutFresh" ) )) # Int64  |-> 0)
  **  ((( &( "keep" ) )) # Int64  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_6 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (2 <= p)),
  ((( &( "cutAfterKeep" ) )) # Int64  |->_)
  **  ((( &( "cutFresh" ) )) # Int64  |-> 0)
  **  ((( &( "keep" ) )) # Int64  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_7 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (2 <= p)),
  ((( &( "cutFresh" ) )) # Int64  |->_)
  **  ((( &( "keep" ) )) # Int64  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  (IntArray.full arr n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cost_for_prime_safety_wit_8 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (2 <= p)),
  ((( &( "keep" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  (IntArray.full arr n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cost_for_prime_safety_wit_9 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (2 <= p)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "after" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "cutFresh" ) )) # Int64  |-> 0)
  **  ((( &( "keep" ) )) # Int64  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  (IntArray.full arr n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cost_for_prime_safety_wit_10 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= keep)) (PreH14 : (keep <= 4611686018427387904)) (PreH15 : (0 <= cutFresh)) (PreH16 : (cutFresh <= 4611686018427387904)) (PreH17 : (0 <= cutAfterKeep)) (PreH18 : (cutAfterKeep <= 4611686018427387904)) (PreH19 : (0 <= after)) (PreH20 : (after <= 4611686018427387904)) (PreH21 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  (IntArray.full arr n values )
  **  ((( &( "v" ) )) # Int64  |-> (Znth i values 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
|--
  “ (((Znth i values 0) <> (INT64_MIN)) \/ (p <> (-1))) ”
  &&  “ (p <> 0) ”
.

Definition cost_for_prime_safety_wit_11 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= keep)) (PreH14 : (keep <= 4611686018427387904)) (PreH15 : (0 <= cutFresh)) (PreH16 : (cutFresh <= 4611686018427387904)) (PreH17 : (0 <= cutAfterKeep)) (PreH18 : (cutAfterKeep <= 4611686018427387904)) (PreH19 : (0 <= after)) (PreH20 : (after <= 4611686018427387904)) (PreH21 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  (IntArray.full arr n values )
  **  ((( &( "v" ) )) # Int64  |-> (Znth i values 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cost_for_prime_safety_wit_12 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (((Znth i values 0) % ( p ) ) = 0)) (PreH2 : (i < n)) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : (0 <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : (0 <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : (0 <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  (IntArray.full arr n values )
  **  ((( &( "v" ) )) # Int64  |-> (Znth i values 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cost_for_prime_safety_wit_13 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH2 : (i < n)) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : (0 <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : (0 <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : (0 <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  (IntArray.full arr n values )
  **  ((( &( "v" ) )) # Int64  |-> (Znth i values 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
|--
  “ ((((Znth i values 0) - 1 ) <> (INT64_MIN)) \/ (p <> (-1))) ”
  &&  “ (p <> 0) ”
.

Definition cost_for_prime_safety_wit_14 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH2 : (i < n)) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : (0 <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : (0 <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : (0 <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  (IntArray.full arr n values )
  **  ((( &( "v" ) )) # Int64  |-> (Znth i values 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
|--
  “ (((Znth i values 0) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i values 0) - 1 )) ”
.

Definition cost_for_prime_safety_wit_15 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH2 : (i < n)) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : (0 <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : (0 <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : (0 <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  (IntArray.full arr n values )
  **  ((( &( "v" ) )) # Int64  |-> (Znth i values 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_16 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH2 : (i < n)) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : (0 <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : (0 <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : (0 <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  (IntArray.full arr n values )
  **  ((( &( "v" ) )) # Int64  |-> (Znth i values 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cost_for_prime_safety_wit_17 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) - 1 ) % ( p ) ) <> 0)) (PreH2 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH3 : (i < n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  (IntArray.full arr n values )
  **  ((( &( "v" ) )) # Int64  |-> (Znth i values 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
|--
  “ ((((Znth i values 0) + 1 ) <> (INT64_MIN)) \/ (p <> (-1))) ”
  &&  “ (p <> 0) ”
.

Definition cost_for_prime_safety_wit_18 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) - 1 ) % ( p ) ) <> 0)) (PreH2 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH3 : (i < n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  (IntArray.full arr n values )
  **  ((( &( "v" ) )) # Int64  |-> (Znth i values 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
|--
  “ (((Znth i values 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i values 0) + 1 )) ”
.

Definition cost_for_prime_safety_wit_19 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) - 1 ) % ( p ) ) <> 0)) (PreH2 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH3 : (i < n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  (IntArray.full arr n values )
  **  ((( &( "v" ) )) # Int64  |-> (Znth i values 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_20 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) - 1 ) % ( p ) ) <> 0)) (PreH2 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH3 : (i < n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  (IntArray.full arr n values )
  **  ((( &( "v" ) )) # Int64  |-> (Znth i values 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cost_for_prime_safety_wit_21 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) + 1 ) % ( p ) ) <> 0)) (PreH2 : ((((Znth i values 0) - 1 ) % ( p ) ) <> 0)) (PreH3 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH4 : (i < n)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : (0 <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : (0 <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : (0 <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  (IntArray.full arr n values )
  **  ((( &( "v" ) )) # Int64  |-> (Znth i values 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_22 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) + 1 ) % ( p ) ) <> 0)) (PreH2 : ((((Znth i values 0) - 1 ) % ( p ) ) <> 0)) (PreH3 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH4 : (i < n)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : (0 <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : (0 <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : (0 <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  (IntArray.full arr n values )
  **  ((( &( "v" ) )) # Int64  |-> (Znth i values 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_23 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) + 1 ) % ( p ) ) <> 0)) (PreH2 : ((((Znth i values 0) - 1 ) % ( p ) ) <> 0)) (PreH3 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH4 : (i < n)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : (0 <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : (0 <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : (0 <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "cost" ) )) # Int64  |->_)
  **  (IntArray.full arr n values )
  **  ((( &( "v" ) )) # Int64  |-> (Znth i values 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_24 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values 0))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : (0 <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : (0 <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : (0 <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : (0 <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : (0 <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_25 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values 0))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : (0 <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : (0 <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : (0 <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : (0 <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : (0 <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_26 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values 0))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : (0 <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : (0 <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : (0 <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : (0 <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : (0 <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_27 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep <> (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_28 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep <> (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_29 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep <> (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_30 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_31 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_32 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_33 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (keep <> (Z.shiftl 1 62))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_34 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (keep <> (Z.shiftl 1 62))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_35 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (keep <> (Z.shiftl 1 62))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_36 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost <> (Z.shiftl 1 62))) (PreH2 : (keep <> (Z.shiftl 1 62))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((keep + cost ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (keep + cost )) ”
.

Definition cost_for_prime_safety_wit_37 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) = (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutFresh" ) )) # Int64  |->_)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_38 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) = (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutFresh" ) )) # Int64  |->_)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_39 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) = (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutFresh" ) )) # Int64  |->_)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_40 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh = (Z.shiftl 1 62))) (PreH2 : ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) = (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutFresh" ) )) # Int64  |->_)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_41 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh = (Z.shiftl 1 62))) (PreH2 : ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) = (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutFresh" ) )) # Int64  |->_)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_42 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh = (Z.shiftl 1 62))) (PreH2 : ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) = (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutFresh" ) )) # Int64  |->_)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_43 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh <> (Z.shiftl 1 62))) (PreH2 : ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) = (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutFresh" ) )) # Int64  |->_)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((cutFresh + a ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (cutFresh + a )) ”
.

Definition cost_for_prime_safety_wit_44 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |->_)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_45 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |->_)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_46 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |->_)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_47 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cost_for_prime_safety_wit_48 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (i > 0)) (PreH2 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_49 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (i > 0)) (PreH2 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_50 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (i > 0)) (PreH2 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_51 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep <> (Z.shiftl 1 62))) (PreH2 : (i > 0)) (PreH3 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((keep + a ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (keep + a )) ”
.

Definition cost_for_prime_safety_wit_52 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : (i > 0)) (PreH3 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_53 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (i <= 0)) (PreH2 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_54 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep <> (Z.shiftl 1 62))) (PreH2 : (i > 0)) (PreH3 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (keep + a ))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_55 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep <> (Z.shiftl 1 62))) (PreH2 : (i > 0)) (PreH3 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (keep + a ))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_56 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (i <= 0)) (PreH2 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_57 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : (i > 0)) (PreH3 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_58 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep <> (Z.shiftl 1 62))) (PreH2 : (i > 0)) (PreH3 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (keep + a ))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_59 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (i <= 0)) (PreH2 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_60 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : (i > 0)) (PreH3 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_61 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH2 : (keep <> (Z.shiftl 1 62))) (PreH3 : (i > 0)) (PreH4 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (keep + a ))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((cutAfterKeep + a ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (cutAfterKeep + a )) ”
.

Definition cost_for_prime_safety_wit_62 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH2 : (i <= 0)) (PreH3 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((cutAfterKeep + a ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (cutAfterKeep + a )) ”
.

Definition cost_for_prime_safety_wit_63 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH2 : (keep = (Z.shiftl 1 62))) (PreH3 : (i > 0)) (PreH4 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((cutAfterKeep + a ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (cutAfterKeep + a )) ”
.

Definition cost_for_prime_safety_wit_64 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) < (keep + a ))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (keep <> (Z.shiftl 1 62))) (PreH4 : (i > 0)) (PreH5 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values 0))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : (0 <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : (0 <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : (0 <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : (0 <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : (0 <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (keep + a ))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((cutAfterKeep + a ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (cutAfterKeep + a )) ”
.

Definition cost_for_prime_safety_wit_65 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (i <= 0)) (PreH4 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((cutAfterKeep + a ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (cutAfterKeep + a )) ”
.

Definition cost_for_prime_safety_wit_66 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (keep = (Z.shiftl 1 62))) (PreH4 : (i > 0)) (PreH5 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values 0))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : (0 <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : (0 <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : (0 <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : (0 <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : (0 <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((cutAfterKeep + a ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (cutAfterKeep + a )) ”
.

Definition cost_for_prime_safety_wit_67 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |->_)
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_68 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |->_)
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_69 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |->_)
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_70 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_71 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_72 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_73 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost <> (Z.shiftl 1 62))) (PreH2 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_74 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost <> (Z.shiftl 1 62))) (PreH2 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_75 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost <> (Z.shiftl 1 62))) (PreH2 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_76 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH2 : (cost <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (((Z.min (cutFresh) (cutAfterKeep)) + cost ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Z.min (cutFresh) (cutAfterKeep)) + cost )) ”
) \/
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH2 : (cost <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (((Z.min (cutFresh) (cutAfterKeep)) + cost ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Z.min (cutFresh) (cutAfterKeep)) + cost )) ”
).

Definition cost_for_prime_safety_wit_76_split_goal_1 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH2 : (cost <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (((Z.min (cutFresh) (cutAfterKeep)) + cost ) <= INT64_MAX) ”
.

Definition cost_for_prime_safety_wit_76_split_goal_2 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH2 : (cost <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((INT64_MIN) <= ((Z.min (cutFresh) (cutAfterKeep)) + cost )) ”
.

Definition cost_for_prime_safety_wit_77 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH2 : (cost <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_78 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH2 : (cost <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> ((Z.min (cutFresh) (cutAfterKeep)) + cost ))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition cost_for_prime_safety_wit_79 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH2 : (cost <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> ((Z.min (cutFresh) (cutAfterKeep)) + cost ))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_80 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH2 : (cost <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition cost_for_prime_safety_wit_81 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH2 : (cost <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> ((Z.min (cutFresh) (cutAfterKeep)) + cost ))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_82 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH2 : (cost <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition cost_for_prime_safety_wit_83 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (after <> (Z.shiftl 1 62))) (PreH2 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH3 : (cost <> (Z.shiftl 1 62))) (PreH4 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> ((Z.min (cutFresh) (cutAfterKeep)) + cost ))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((after + cost ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (after + cost )) ”
.

Definition cost_for_prime_safety_wit_84 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (after <> (Z.shiftl 1 62))) (PreH2 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH3 : (cost <> (Z.shiftl 1 62))) (PreH4 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((after + cost ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (after + cost )) ”
.

Definition cost_for_prime_safety_wit_85 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((after + cost ) < ((Z.min (cutFresh) (cutAfterKeep)) + cost ))) (PreH2 : (after <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH4 : (cost <> (Z.shiftl 1 62))) (PreH5 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values 0))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : (0 <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : (0 <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : (0 <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : (0 <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : (0 <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> ((Z.min (cutFresh) (cutAfterKeep)) + cost ))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((after + cost ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (after + cost )) ”
.

Definition cost_for_prime_safety_wit_86 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((after + cost ) < (Z.shiftl 1 62))) (PreH2 : (after <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH4 : (cost <> (Z.shiftl 1 62))) (PreH5 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values 0))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : (0 <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : (0 <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : (0 <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : (0 <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : (0 <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "cutFresh" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> keep)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "from" ) )) # Int64  |-> keep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "cost" ) )) # Int64  |-> cost)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  ((( &( "after" ) )) # Int64  |-> after)
  **  (IntArray.full arr n values )
|--
  “ ((after + cost ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (after + cost )) ”
.

Definition cost_for_prime_safety_wit_87 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "after" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  (IntArray.full arr n values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition cost_for_prime_safety_wit_88 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "after" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))
  **  ((( &( "cutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "cutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "keep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "p" ) )) # Int64  |-> p)
  **  (IntArray.full arr n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cost_for_prime_entail_wit_1 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (2 <= p)),
  (IntArray.full arr n values )
|--
  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 4611686018427387904) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 4611686018427387904) ”
  &&  “ (0 <= (Z.shiftl 1 62)) ”
  &&  “ ((Z.shiftl 1 62) <= 4611686018427387904) ”
  &&  “ (0 <= (Z.shiftl 1 62)) ”
  &&  “ ((Z.shiftl 1 62) <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p 0 0 0 (Z.shiftl 1 62) (Z.shiftl 1 62) ) ”
  &&  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (2 <= p)),
  TT && emp 
|--
  “ (CostForPrimeState values a b p 0 0 0 (Z.shiftl 1 62) (Z.shiftl 1 62) ) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (2 <= p)),
  (CostForPrimeState values a b p 0 0 0 (Z.shiftl 1 62) (Z.shiftl 1 62) )
.

Definition cost_for_prime_entail_wit_2_1 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (((Znth i values 0) % ( p ) ) = 0)) (PreH2 : (i < n)) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : (0 <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : (0 <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : (0 <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (IntArray.full arr n values )
|--
  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth i values 0) = (Znth i values 0)) ”
  &&  “ (2 <= (Znth i values 0)) ”
  &&  “ ((Znth i values 0) <= 1000000000) ”
  &&  “ (0 = (ElemCost (b) (p) ((Znth i values 0)))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (((Znth i values 0) % ( p ) ) = 0)) (PreH2 : (i < n)) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : (0 <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : (0 <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : (0 <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ (0 = (ElemCost (b) (p) ((Znth i values 0)))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_2_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (((Znth i values 0) % ( p ) ) = 0)) (PreH2 : (i < n)) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= keep)) (PreH15 : (keep <= 4611686018427387904)) (PreH16 : (0 <= cutFresh)) (PreH17 : (cutFresh <= 4611686018427387904)) (PreH18 : (0 <= cutAfterKeep)) (PreH19 : (cutAfterKeep <= 4611686018427387904)) (PreH20 : (0 <= after)) (PreH21 : (after <= 4611686018427387904)) (PreH22 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (0 = (ElemCost (b) (p) ((Znth i values 0))))
.

Definition cost_for_prime_entail_wit_2_2 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) - 1 ) % ( p ) ) = 0)) (PreH2 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH3 : (i < n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (IntArray.full arr n values )
|--
  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth i values 0) = (Znth i values 0)) ”
  &&  “ (2 <= (Znth i values 0)) ”
  &&  “ ((Znth i values 0) <= 1000000000) ”
  &&  “ (b = (ElemCost (b) (p) ((Znth i values 0)))) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) - 1 ) % ( p ) ) = 0)) (PreH2 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH3 : (i < n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ (b = (ElemCost (b) (p) ((Znth i values 0)))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_2_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) - 1 ) % ( p ) ) = 0)) (PreH2 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH3 : (i < n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (b = (ElemCost (b) (p) ((Znth i values 0))))
.

Definition cost_for_prime_entail_wit_2_3 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) + 1 ) % ( p ) ) = 0)) (PreH2 : ((((Znth i values 0) - 1 ) % ( p ) ) <> 0)) (PreH3 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH4 : (i < n)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : (0 <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : (0 <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : (0 <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (IntArray.full arr n values )
|--
  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth i values 0) = (Znth i values 0)) ”
  &&  “ (2 <= (Znth i values 0)) ”
  &&  “ ((Znth i values 0) <= 1000000000) ”
  &&  “ (b = (ElemCost (b) (p) ((Znth i values 0)))) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) + 1 ) % ( p ) ) = 0)) (PreH2 : ((((Znth i values 0) - 1 ) % ( p ) ) <> 0)) (PreH3 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH4 : (i < n)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : (0 <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : (0 <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : (0 <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ (b = (ElemCost (b) (p) ((Znth i values 0)))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_2_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) + 1 ) % ( p ) ) = 0)) (PreH2 : ((((Znth i values 0) - 1 ) % ( p ) ) <> 0)) (PreH3 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH4 : (i < n)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : (0 <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : (0 <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : (0 <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (b = (ElemCost (b) (p) ((Znth i values 0))))
.

Definition cost_for_prime_entail_wit_2_4 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) + 1 ) % ( p ) ) <> 0)) (PreH2 : ((((Znth i values 0) - 1 ) % ( p ) ) <> 0)) (PreH3 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH4 : (i < n)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : (0 <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : (0 <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : (0 <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (IntArray.full arr n values )
|--
  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth i values 0) = (Znth i values 0)) ”
  &&  “ (2 <= (Znth i values 0)) ”
  &&  “ ((Znth i values 0) <= 1000000000) ”
  &&  “ ((Z.shiftl 1 62) = (ElemCost (b) (p) ((Znth i values 0)))) ”
  &&  “ (0 <= (Z.shiftl 1 62)) ”
  &&  “ ((Z.shiftl 1 62) <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) + 1 ) % ( p ) ) <> 0)) (PreH2 : ((((Znth i values 0) - 1 ) % ( p ) ) <> 0)) (PreH3 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH4 : (i < n)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : (0 <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : (0 <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : (0 <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = (ElemCost (b) (p) ((Znth i values 0)))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_2_4_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((((Znth i values 0) + 1 ) % ( p ) ) <> 0)) (PreH2 : ((((Znth i values 0) - 1 ) % ( p ) ) <> 0)) (PreH3 : (((Znth i values 0) % ( p ) ) <> 0)) (PreH4 : (i < n)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= keep)) (PreH17 : (keep <= 4611686018427387904)) (PreH18 : (0 <= cutFresh)) (PreH19 : (cutFresh <= 4611686018427387904)) (PreH20 : (0 <= cutAfterKeep)) (PreH21 : (cutAfterKeep <= 4611686018427387904)) (PreH22 : (0 <= after)) (PreH23 : (after <= 4611686018427387904)) (PreH24 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.shiftl 1 62) = (ElemCost (b) (p) ((Znth i values 0))))
.

Definition cost_for_prime_entail_wit_3_1 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) = (Z.min ((Z.shiftl 1 62)) ((keep + cost )))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) (((Z.shiftl 1 62) + cost )))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_3_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (keep = (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) (((Z.shiftl 1 62) + cost ))))
.

Definition cost_for_prime_entail_wit_3_2 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (keep <> (Z.shiftl 1 62))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) = (Z.min ((Z.shiftl 1 62)) ((keep + cost )))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (keep <> (Z.shiftl 1 62))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((keep + (Z.shiftl 1 62) )))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_3_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (keep <> (Z.shiftl 1 62))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((keep + (Z.shiftl 1 62) ))))
.

Definition cost_for_prime_entail_wit_3_3 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost <> (Z.shiftl 1 62))) (PreH2 : (keep <> (Z.shiftl 1 62))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nkeep" ) )) # Int64  |-> (keep + cost ))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) = (Z.min ((Z.shiftl 1 62)) ((keep + cost )))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost <> (Z.shiftl 1 62))) (PreH2 : (keep <> (Z.shiftl 1 62))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((keep + cost ) = (Z.min ((Z.shiftl 1 62)) ((keep + cost )))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_3_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost <> (Z.shiftl 1 62))) (PreH2 : (keep <> (Z.shiftl 1 62))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((keep + cost ) = (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
.

Definition cost_for_prime_entail_wit_4_1 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh = (Z.shiftl 1 62))) (PreH2 : ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) = (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a )))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh = (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) (((Z.shiftl 1 62) + a )))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_4_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh = (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) (((Z.shiftl 1 62) + a ))))
.

Definition cost_for_prime_entail_wit_4_2 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh <> (Z.shiftl 1 62))) (PreH2 : ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) = (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutFresh" ) )) # Int64  |-> (cutFresh + a ))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a )))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh <> (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((cutFresh + a ) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a )))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_4_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh <> (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((cutFresh + a ) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
.

Definition cost_for_prime_entail_wit_5_1 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) < (keep + a ))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (keep <> (Z.shiftl 1 62))) (PreH4 : (i > 0)) (PreH5 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values 0))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : (0 <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : (0 <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : (0 <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : (0 <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : (0 <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (cutAfterKeep + a ))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) < (keep + a ))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (keep <> (Z.shiftl 1 62))) (PreH4 : (i > 0)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((cutAfterKeep + a ) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_5_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) < (keep + a ))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (keep <> (Z.shiftl 1 62))) (PreH4 : (i > 0)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((cutAfterKeep + a ) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
.

Definition cost_for_prime_entail_wit_5_2 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (i <= 0)) (PreH4 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (cutAfterKeep + a ))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (i <= 0)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((cutAfterKeep + a ) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_5_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (i <= 0)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((cutAfterKeep + a ) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
.

Definition cost_for_prime_entail_wit_5_3 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (keep = (Z.shiftl 1 62))) (PreH4 : (i > 0)) (PreH5 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values 0))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : (0 <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : (0 <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : (0 <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : (0 <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : (0 <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (cutAfterKeep + a ))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (keep = (Z.shiftl 1 62))) (PreH4 : (i > 0)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((cutAfterKeep + a ) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max (((Z.shiftl 1 62) + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_5_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) < (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (keep = (Z.shiftl 1 62))) (PreH4 : (i > 0)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((cutAfterKeep + a ) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max (((Z.shiftl 1 62) + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
.

Definition cost_for_prime_entail_wit_5_4 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (keep = (Z.shiftl 1 62))) (PreH3 : (i > 0)) (PreH4 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (keep = (Z.shiftl 1 62))) (PreH3 : (i > 0)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.shiftl 1 62) + a )) ((Z.max (((Z.shiftl 1 62) + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_5_4_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (keep = (Z.shiftl 1 62))) (PreH3 : (i > 0)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.shiftl 1 62) + a )) ((Z.max (((Z.shiftl 1 62) + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
.

Definition cost_for_prime_entail_wit_5_5 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (i <= 0)) (PreH3 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (i <= 0)) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.shiftl 1 62) + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_5_5_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (i <= 0)) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.shiftl 1 62) + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
.

Definition cost_for_prime_entail_wit_5_6 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (keep <> (Z.shiftl 1 62))) (PreH3 : (i > 0)) (PreH4 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (keep + a ))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (keep <> (Z.shiftl 1 62))) (PreH3 : (i > 0)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((keep + a ) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.shiftl 1 62) + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_5_6_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep = (Z.shiftl 1 62))) (PreH2 : (keep <> (Z.shiftl 1 62))) (PreH3 : (i > 0)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((keep + a ) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.shiftl 1 62) + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
.

Definition cost_for_prime_entail_wit_5_7 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) >= (keep + a ))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (keep <> (Z.shiftl 1 62))) (PreH4 : (i > 0)) (PreH5 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values 0))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : (0 <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : (0 <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : (0 <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : (0 <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : (0 <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (keep + a ))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) >= (keep + a ))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (keep <> (Z.shiftl 1 62))) (PreH4 : (i > 0)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((keep + a ) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_5_7_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) >= (keep + a ))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (keep <> (Z.shiftl 1 62))) (PreH4 : (i > 0)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((keep + a ) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
.

Definition cost_for_prime_entail_wit_5_8 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) >= (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (i <= 0)) (PreH4 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) >= (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (i <= 0)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_5_8_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) >= (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (i <= 0)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
.

Definition cost_for_prime_entail_wit_5_9 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) >= (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (keep = (Z.shiftl 1 62))) (PreH4 : (i > 0)) (PreH5 : ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) = (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values 0))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : (0 <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : (0 <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : (0 <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : (0 <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : (0 <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) >= (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (keep = (Z.shiftl 1 62))) (PreH4 : (i > 0)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max (((Z.shiftl 1 62) + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_5_9_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((cutAfterKeep + a ) >= (Z.shiftl 1 62))) (PreH2 : (cutAfterKeep <> (Z.shiftl 1 62))) (PreH3 : (keep = (Z.shiftl 1 62))) (PreH4 : (i > 0)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max (((Z.shiftl 1 62) + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
.

Definition cost_for_prime_entail_wit_6_1 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh < cutAfterKeep)) (PreH2 : ((Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "best_prev_cut" ) )) # Int64  |-> cutFresh)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh < cutAfterKeep)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ (cutFresh = (Z.min (cutFresh) (cutAfterKeep))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_6_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh < cutAfterKeep)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (cutFresh = (Z.min (cutFresh) (cutAfterKeep)))
.

Definition cost_for_prime_entail_wit_6_2 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh >= cutAfterKeep)) (PreH2 : ((Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "best_prev_cut" ) )) # Int64  |-> cutAfterKeep)
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "best_prev_cut" ) )) # Int64  |-> (Z.min (cutFresh) (cutAfterKeep)))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh >= cutAfterKeep)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ (cutAfterKeep = (Z.min (cutFresh) (cutAfterKeep))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_6_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutFresh >= cutAfterKeep)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (cutAfterKeep = (Z.min (cutFresh) (cutAfterKeep)))
.

Definition cost_for_prime_entail_wit_7_1 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((after + cost ) < ((Z.min (cutFresh) (cutAfterKeep)) + cost ))) (PreH2 : (after <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH4 : (cost <> (Z.shiftl 1 62))) (PreH5 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values 0))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : (0 <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : (0 <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : (0 <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : (0 <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : (0 <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (after + cost ))
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost )))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "nafter" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((after + cost ) < ((Z.min (cutFresh) (cutAfterKeep)) + cost ))) (PreH2 : (after <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH4 : (cost <> (Z.shiftl 1 62))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((after + cost ) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost )))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_7_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((after + cost ) < ((Z.min (cutFresh) (cutAfterKeep)) + cost ))) (PreH2 : (after <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH4 : (cost <> (Z.shiftl 1 62))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((after + cost ) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))
.

Definition cost_for_prime_entail_wit_7_2 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((after + cost ) < (Z.shiftl 1 62))) (PreH2 : (after <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH4 : (cost <> (Z.shiftl 1 62))) (PreH5 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values 0))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : (0 <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : (0 <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : (0 <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : (0 <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : (0 <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (after + cost ))
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost )))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "nafter" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((after + cost ) < (Z.shiftl 1 62))) (PreH2 : (after <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH4 : (cost <> (Z.shiftl 1 62))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((after + cost ) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.shiftl 1 62) + cost )) ((after + cost )))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_7_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((after + cost ) < (Z.shiftl 1 62))) (PreH2 : (after <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH4 : (cost <> (Z.shiftl 1 62))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((after + cost ) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.shiftl 1 62) + cost )) ((after + cost ))))))
.

Definition cost_for_prime_entail_wit_7_3 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (after = (Z.shiftl 1 62))) (PreH2 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH3 : (cost <> (Z.shiftl 1 62))) (PreH4 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost )))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "nafter" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (after = (Z.shiftl 1 62))) (PreH2 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH3 : (cost <> (Z.shiftl 1 62))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.shiftl 1 62) + cost )) (((Z.shiftl 1 62) + cost )))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_7_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (after = (Z.shiftl 1 62))) (PreH2 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH3 : (cost <> (Z.shiftl 1 62))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.shiftl 1 62) + cost )) (((Z.shiftl 1 62) + cost ))))))
.

Definition cost_for_prime_entail_wit_7_4 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (after = (Z.shiftl 1 62))) (PreH2 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH3 : (cost <> (Z.shiftl 1 62))) (PreH4 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> ((Z.min (cutFresh) (cutAfterKeep)) + cost ))
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost )))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "nafter" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (after = (Z.shiftl 1 62))) (PreH2 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH3 : (cost <> (Z.shiftl 1 62))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ (((Z.min (cutFresh) (cutAfterKeep)) + cost ) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) (((Z.shiftl 1 62) + cost )))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_7_4_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (after = (Z.shiftl 1 62))) (PreH2 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH3 : (cost <> (Z.shiftl 1 62))) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (v = (Znth i values 0))) (PreH16 : (2 <= v)) (PreH17 : (v <= 1000000000)) (PreH18 : (cost = (ElemCost (b) (p) (v)))) (PreH19 : (0 <= cost)) (PreH20 : (cost <= 4611686018427387904)) (PreH21 : (0 <= keep)) (PreH22 : (keep <= 4611686018427387904)) (PreH23 : (0 <= cutFresh)) (PreH24 : (cutFresh <= 4611686018427387904)) (PreH25 : (0 <= cutAfterKeep)) (PreH26 : (cutAfterKeep <= 4611686018427387904)) (PreH27 : (0 <= after)) (PreH28 : (after <= 4611686018427387904)) (PreH29 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (((Z.min (cutFresh) (cutAfterKeep)) + cost ) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) (((Z.shiftl 1 62) + cost ))))))
.

Definition cost_for_prime_entail_wit_7_5 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((after + cost ) >= ((Z.min (cutFresh) (cutAfterKeep)) + cost ))) (PreH2 : (after <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH4 : (cost <> (Z.shiftl 1 62))) (PreH5 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values 0))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : (0 <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : (0 <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : (0 <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : (0 <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : (0 <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> ((Z.min (cutFresh) (cutAfterKeep)) + cost ))
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost )))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "nafter" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((after + cost ) >= ((Z.min (cutFresh) (cutAfterKeep)) + cost ))) (PreH2 : (after <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH4 : (cost <> (Z.shiftl 1 62))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ (((Z.min (cutFresh) (cutAfterKeep)) + cost ) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost )))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_7_5_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((after + cost ) >= ((Z.min (cutFresh) (cutAfterKeep)) + cost ))) (PreH2 : (after <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) <> (Z.shiftl 1 62))) (PreH4 : (cost <> (Z.shiftl 1 62))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (((Z.min (cutFresh) (cutAfterKeep)) + cost ) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))
.

Definition cost_for_prime_entail_wit_7_6 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((after + cost ) >= (Z.shiftl 1 62))) (PreH2 : (after <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH4 : (cost <> (Z.shiftl 1 62))) (PreH5 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (2 <= p)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (v = (Znth i values 0))) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (cost = (ElemCost (b) (p) (v)))) (PreH21 : (0 <= cost)) (PreH22 : (cost <= 4611686018427387904)) (PreH23 : (0 <= keep)) (PreH24 : (keep <= 4611686018427387904)) (PreH25 : (0 <= cutFresh)) (PreH26 : (cutFresh <= 4611686018427387904)) (PreH27 : (0 <= cutAfterKeep)) (PreH28 : (cutAfterKeep <= 4611686018427387904)) (PreH29 : (0 <= after)) (PreH30 : (after <= 4611686018427387904)) (PreH31 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost )))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "nafter" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((after + cost ) >= (Z.shiftl 1 62))) (PreH2 : (after <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH4 : (cost <> (Z.shiftl 1 62))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.shiftl 1 62) + cost )) ((after + cost )))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_7_6_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((after + cost ) >= (Z.shiftl 1 62))) (PreH2 : (after <> (Z.shiftl 1 62))) (PreH3 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.shiftl 1 62))) (PreH4 : (cost <> (Z.shiftl 1 62))) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (2 <= p)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (v = (Znth i values 0))) (PreH17 : (2 <= v)) (PreH18 : (v <= 1000000000)) (PreH19 : (cost = (ElemCost (b) (p) (v)))) (PreH20 : (0 <= cost)) (PreH21 : (cost <= 4611686018427387904)) (PreH22 : (0 <= keep)) (PreH23 : (keep <= 4611686018427387904)) (PreH24 : (0 <= cutFresh)) (PreH25 : (cutFresh <= 4611686018427387904)) (PreH26 : (0 <= cutAfterKeep)) (PreH27 : (cutAfterKeep <= 4611686018427387904)) (PreH28 : (0 <= after)) (PreH29 : (after <= 4611686018427387904)) (PreH30 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.shiftl 1 62) + cost )) ((after + cost ))))))
.

Definition cost_for_prime_entail_wit_7_7 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : ((Z.min (cutFresh) (cutAfterKeep)) = (Z.min (cutFresh) (cutAfterKeep)))) (PreH3 : (0 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (0 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (2 <= p)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (v = (Znth i values 0))) (PreH15 : (2 <= v)) (PreH16 : (v <= 1000000000)) (PreH17 : (cost = (ElemCost (b) (p) (v)))) (PreH18 : (0 <= cost)) (PreH19 : (cost <= 4611686018427387904)) (PreH20 : (0 <= keep)) (PreH21 : (keep <= 4611686018427387904)) (PreH22 : (0 <= cutFresh)) (PreH23 : (cutFresh <= 4611686018427387904)) (PreH24 : (0 <= cutAfterKeep)) (PreH25 : (cutAfterKeep <= 4611686018427387904)) (PreH26 : (0 <= after)) (PreH27 : (after <= 4611686018427387904)) (PreH28 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((( &( "nafter" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
|--
  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost )))))) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (v = (Znth i values 0)) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (cost = (ElemCost (b) (p) (v))) ”
  &&  “ (0 <= cost) ”
  &&  “ (cost <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  ((( &( "nafter" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))
  **  ((( &( "ncutAfterKeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
  **  ((( &( "ncutFresh" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
  **  ((( &( "nkeep" ) )) # Int64  |-> (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
  **  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + (Z.shiftl 1 62) )) ((after + (Z.shiftl 1 62) )))))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_7_7_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cost = (Z.shiftl 1 62))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.shiftl 1 62) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + (Z.shiftl 1 62) )) ((after + (Z.shiftl 1 62) ))))))
.

Definition cost_for_prime_entail_wit_8 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : ((Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) = (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values 0))) (PreH14 : (2 <= v)) (PreH15 : (v <= 1000000000)) (PreH16 : (cost = (ElemCost (b) (p) (v)))) (PreH17 : (0 <= cost)) (PreH18 : (cost <= 4611686018427387904)) (PreH19 : (0 <= keep)) (PreH20 : (keep <= 4611686018427387904)) (PreH21 : (0 <= cutFresh)) (PreH22 : (cutFresh <= 4611686018427387904)) (PreH23 : (0 <= cutAfterKeep)) (PreH24 : (cutAfterKeep <= 4611686018427387904)) (PreH25 : (0 <= after)) (PreH26 : (after <= 4611686018427387904)) (PreH27 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (IntArray.full arr n values )
|--
  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (Z.min ((Z.shiftl 1 62)) ((keep + cost )))) ”
  &&  “ ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) <= 4611686018427387904) ”
  &&  “ (0 <= (Z.min ((Z.shiftl 1 62)) ((cutFresh + a )))) ”
  &&  “ ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) <= 4611686018427387904) ”
  &&  “ (0 <= (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) <= 4611686018427387904) ”
  &&  “ (0 <= (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost )))))) ”
  &&  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p (i + 1 ) (Z.min ((Z.shiftl 1 62)) ((keep + cost ))) (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) ) ”
  &&  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values 0))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : (0 <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : (0 <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : (0 <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : (0 <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : (0 <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ (CostForPrimeState values a b p (i + 1 ) (Z.min ((Z.shiftl 1 62)) ((keep + cost ))) (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) ) ”
  &&  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) <= 4611686018427387904) ”
  &&  “ (0 <= (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost )))))) ”
  &&  “ ((Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) <= 4611686018427387904) ”
  &&  “ (0 <= (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) )))))))) ”
  &&  “ ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) <= 4611686018427387904) ”
  &&  “ (0 <= (Z.min ((Z.shiftl 1 62)) ((cutFresh + a )))) ”
  &&  “ ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) <= 4611686018427387904) ”
  &&  “ (0 <= (Z.min ((Z.shiftl 1 62)) ((keep + cost )))) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_8_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values 0))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : (0 <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : (0 <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : (0 <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : (0 <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : (0 <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (CostForPrimeState values a b p (i + 1 ) (Z.min ((Z.shiftl 1 62)) ((keep + cost ))) (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) )
.

Definition cost_for_prime_entail_wit_8_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values 0))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : (0 <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : (0 <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : (0 <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : (0 <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : (0 <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))) <= 4611686018427387904)
.

Definition cost_for_prime_entail_wit_8_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values 0))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : (0 <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : (0 <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : (0 <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : (0 <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : (0 <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (0 <= (Z.min ((Z.shiftl 1 62)) ((Z.min (((Z.min (cutFresh) (cutAfterKeep)) + cost )) ((after + cost ))))))
.

Definition cost_for_prime_entail_wit_8_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values 0))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : (0 <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : (0 <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : (0 <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : (0 <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : (0 <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))) <= 4611686018427387904)
.

Definition cost_for_prime_entail_wit_8_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values 0))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : (0 <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : (0 <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : (0 <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : (0 <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : (0 <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (0 <= (Z.min ((Z.shiftl 1 62)) ((Z.min ((cutAfterKeep + a )) ((Z.max ((keep + a )) (((Z.shiftl 1 62) - (i * (Z.shiftl 1 62) ) ))))))))
.

Definition cost_for_prime_entail_wit_8_split_goal_6 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values 0))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : (0 <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : (0 <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : (0 <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : (0 <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : (0 <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))) <= 4611686018427387904)
.

Definition cost_for_prime_entail_wit_8_split_goal_7 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values 0))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : (0 <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : (0 <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : (0 <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : (0 <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : (0 <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (0 <= (Z.min ((Z.shiftl 1 62)) ((cutFresh + a ))))
.

Definition cost_for_prime_entail_wit_8_split_goal_8 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values 0))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : (0 <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : (0 <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : (0 <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : (0 <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : (0 <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  ((Z.min ((Z.shiftl 1 62)) ((keep + cost ))) <= 4611686018427387904)
.

Definition cost_for_prime_entail_wit_8_split_goal_9 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (v: Z) (cost: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : (2 <= p)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values 0))) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (cost = (ElemCost (b) (p) (v)))) (PreH16 : (0 <= cost)) (PreH17 : (cost <= 4611686018427387904)) (PreH18 : (0 <= keep)) (PreH19 : (keep <= 4611686018427387904)) (PreH20 : (0 <= cutFresh)) (PreH21 : (cutFresh <= 4611686018427387904)) (PreH22 : (0 <= cutAfterKeep)) (PreH23 : (cutAfterKeep <= 4611686018427387904)) (PreH24 : (0 <= after)) (PreH25 : (after <= 4611686018427387904)) (PreH26 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (0 <= (Z.min ((Z.shiftl 1 62)) ((keep + cost ))))
.

Definition cost_for_prime_entail_wit_9_1 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep < after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (IntArray.full arr n values )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 2000000000000000) ”
  &&  “ (CostForPrime values a b p cutAfterKeep ) ”
  &&  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep < after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ (CostForPrime values a b p cutAfterKeep ) ”
  &&  “ (cutAfterKeep <= 2000000000000000) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_9_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep < after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (CostForPrime values a b p cutAfterKeep )
.

Definition cost_for_prime_entail_wit_9_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep < after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (cutAfterKeep <= 2000000000000000)
.

Definition cost_for_prime_entail_wit_9_2 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep < keep)) (PreH2 : (after >= keep)) (PreH3 : (i >= n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (IntArray.full arr n values )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 2000000000000000) ”
  &&  “ (CostForPrime values a b p cutAfterKeep ) ”
  &&  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep < keep)) (PreH2 : (after >= keep)) (PreH3 : (i >= n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ (CostForPrime values a b p cutAfterKeep ) ”
  &&  “ (cutAfterKeep <= 2000000000000000) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_9_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep < keep)) (PreH2 : (after >= keep)) (PreH3 : (i >= n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (CostForPrime values a b p cutAfterKeep )
.

Definition cost_for_prime_entail_wit_9_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep < keep)) (PreH2 : (after >= keep)) (PreH3 : (i >= n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (cutAfterKeep <= 2000000000000000)
.

Definition cost_for_prime_entail_wit_9_3 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep >= after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (IntArray.full arr n values )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 2000000000000000) ”
  &&  “ (CostForPrime values a b p after ) ”
  &&  (IntArray.full arr n values )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep >= after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  TT && emp 
|--
  “ (CostForPrime values a b p after ) ”
  &&  “ (after <= 2000000000000000) ”
  &&  emp
).

Definition cost_for_prime_entail_wit_9_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep >= after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (CostForPrime values a b p after )
.

Definition cost_for_prime_entail_wit_9_3_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep >= after)) (PreH2 : (after < keep)) (PreH3 : (i >= n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (after <= 2000000000000000)
.

Definition cost_for_prime_entail_wit_9_4 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (cutAfterKeep >= keep)) (PreH2 : (after >= keep)) (PreH3 : (i >= n)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (2 <= p)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= keep)) (PreH16 : (keep <= 4611686018427387904)) (PreH17 : (0 <= cutFresh)) (PreH18 : (cutFresh <= 4611686018427387904)) (PreH19 : (0 <= cutAfterKeep)) (PreH20 : (cutAfterKeep <= 4611686018427387904)) (PreH21 : (0 <= after)) (PreH22 : (after <= 4611686018427387904)) (PreH23 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (IntArray.full arr n values )
|--
  (“ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (keep = 4611686018427387904) ”
  &&  “ (CostForPrime values a b p keep ) ”
  &&  (IntArray.full arr n values ))
  ||
  (“ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 2000000000000000) ”
  &&  “ (CostForPrime values a b p keep ) ”
  &&  (IntArray.full arr n values ))
.

Definition cost_for_prime_return_wit_1 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z) (best: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (0 <= keep)) (PreH5 : (keep <= 4611686018427387904)) (PreH6 : (0 <= cutFresh)) (PreH7 : (cutFresh <= 4611686018427387904)) (PreH8 : (0 <= cutAfterKeep)) (PreH9 : (cutAfterKeep <= 4611686018427387904)) (PreH10 : (0 <= after)) (PreH11 : (after <= 4611686018427387904)) (PreH12 : (best = 4611686018427387904)) (PreH13 : (CostForPrime values a b p best )),
  (IntArray.full arr n values )
|--
  “ (CostForPrime values a b p best ) ”
  &&  “ (best = 4611686018427387904) ”
  &&  (IntArray.full arr n values )
.

Definition cost_for_prime_return_wit_2 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z) (best: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (0 <= keep)) (PreH5 : (keep <= 4611686018427387904)) (PreH6 : (0 <= cutFresh)) (PreH7 : (cutFresh <= 4611686018427387904)) (PreH8 : (0 <= cutAfterKeep)) (PreH9 : (cutAfterKeep <= 4611686018427387904)) (PreH10 : (0 <= after)) (PreH11 : (after <= 4611686018427387904)) (PreH12 : (0 <= best)) (PreH13 : (best <= 2000000000000000)) (PreH14 : (CostForPrime values a b p best )),
  (IntArray.full arr n values )
|--
  “ (CostForPrime values a b p best ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 2000000000000000) ”
  &&  (IntArray.full arr n values )
.

Definition cost_for_prime_partial_solve_wit_1 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (p: Z) (i: Z) (keep: Z) (cutFresh: Z) (cutAfterKeep: Z) (after: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (2 <= p)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= keep)) (PreH14 : (keep <= 4611686018427387904)) (PreH15 : (0 <= cutFresh)) (PreH16 : (cutFresh <= 4611686018427387904)) (PreH17 : (0 <= cutAfterKeep)) (PreH18 : (cutAfterKeep <= 4611686018427387904)) (PreH19 : (0 <= after)) (PreH20 : (after <= 4611686018427387904)) (PreH21 : (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after )),
  (IntArray.full arr n values )
|--
  “ (i < n) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (2 <= p) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= keep) ”
  &&  “ (keep <= 4611686018427387904) ”
  &&  “ (0 <= cutFresh) ”
  &&  “ (cutFresh <= 4611686018427387904) ”
  &&  “ (0 <= cutAfterKeep) ”
  &&  “ (cutAfterKeep <= 4611686018427387904) ”
  &&  “ (0 <= after) ”
  &&  “ (after <= 4611686018427387904) ”
  &&  “ (CostForPrimeState values a b p i keep cutFresh cutAfterKeep after ) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i arr i 0 n values )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  ((( &( "nprime" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  (IntArray.full arr n values )
  **  (Int64Array.full_shape primes 256 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "nprime" ) )) # Int  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  (IntArray.full arr n values )
  **  (Int64Array.full_shape primes 256 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "nprime" ) )) # Int  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  (IntArray.full arr n values )
  **  (Int64Array.full_shape primes 256 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH9 : ((-1) <= d)) (PreH10 : (d <= 2)) (PreH11 : (0 <= nprime)) (PreH12 : (nprime <= (60 * (d + 1 ) ))) (PreH13 : (((@Zlength Z) (ps)) = nprime)) (PreH14 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "nprime" ) )) # Int  |-> nprime)
  **  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z)  (PreH1 : (d <= 1)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= (60 * (d + 1 ) ))) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (IntArray.full arr n values )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "nprime" ) )) # Int  |-> nprime)
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (((Znth 0 values 0) + d ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 values 0) + d )) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z)  (PreH1 : (d <= 1)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= (60 * (d + 1 ) ))) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "nprime" ) )) # Int  |-> nprime)
  **  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z) (fs: (@list Z))  (PreH1 : (AddFactorsResult ((Znth 0 values 0) + d ) fs )) (PreH2 : (0 <= ((@Zlength Z) (fs)))) (PreH3 : (((@Zlength Z) (fs)) <= 30)) (PreH4 : (d <= 1)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : ((-1) <= d)) (PreH14 : (d <= 2)) (PreH15 : (0 <= nprime)) (PreH16 : (nprime <= (60 * (d + 1 ) ))) (PreH17 : (((@Zlength Z) (ps)) = nprime)) (PreH18 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (IntArray.full arr n values )
  **  ((( &( "nprime" ) )) # Int  |-> (nprime + ((@Zlength Z) (fs)) ))
  **  (Int64Array.seg primes 0 (nprime + ((@Zlength Z) (fs)) ) ((@app Z) (ps) (fs)) )
  **  (Int64Array.seg_shape primes (nprime + ((@Zlength Z) (fs)) ) 256 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (((Znth (n - 1 ) values 0) + d ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (n - 1 ) values 0) + d )) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z) (fs: (@list Z))  (PreH1 : (AddFactorsResult ((Znth 0 values 0) + d ) fs )) (PreH2 : (0 <= ((@Zlength Z) (fs)))) (PreH3 : (((@Zlength Z) (fs)) <= 30)) (PreH4 : (d <= 1)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : ((-1) <= d)) (PreH14 : (d <= 2)) (PreH15 : (0 <= nprime)) (PreH16 : (nprime <= (60 * (d + 1 ) ))) (PreH17 : (((@Zlength Z) (ps)) = nprime)) (PreH18 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  ((( &( "nprime" ) )) # Int  |-> (nprime + ((@Zlength Z) (fs)) ))
  **  (Int64Array.seg primes 0 (nprime + ((@Zlength Z) (fs)) ) ((@app Z) (ps) (fs)) )
  **  (Int64Array.seg_shape primes (nprime + ((@Zlength Z) (fs)) ) 256 )
  **  (IntArray.full arr n values )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z) (fs: (@list Z))  (PreH1 : (AddFactorsResult ((Znth 0 values 0) + d ) fs )) (PreH2 : (0 <= ((@Zlength Z) (fs)))) (PreH3 : (((@Zlength Z) (fs)) <= 30)) (PreH4 : (d <= 1)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : ((-1) <= d)) (PreH14 : (d <= 2)) (PreH15 : (0 <= nprime)) (PreH16 : (nprime <= (60 * (d + 1 ) ))) (PreH17 : (((@Zlength Z) (ps)) = nprime)) (PreH18 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  ((( &( "nprime" ) )) # Int  |-> (nprime + ((@Zlength Z) (fs)) ))
  **  (Int64Array.seg primes 0 (nprime + ((@Zlength Z) (fs)) ) ((@app Z) (ps) (fs)) )
  **  (Int64Array.seg_shape primes (nprime + ((@Zlength Z) (fs)) ) 256 )
  **  (IntArray.full arr n values )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z) (fs: (@list Z)) (fs_2: (@list Z))  (PreH1 : (AddFactorsResult ((Znth (n - 1 ) values 0) + d ) fs_2 )) (PreH2 : (0 <= ((@Zlength Z) (fs_2)))) (PreH3 : (((@Zlength Z) (fs_2)) <= 30)) (PreH4 : (AddFactorsResult ((Znth 0 values 0) + d ) fs )) (PreH5 : (0 <= ((@Zlength Z) (fs)))) (PreH6 : (((@Zlength Z) (fs)) <= 30)) (PreH7 : (d <= 1)) (PreH8 : (0 <= a)) (PreH9 : (a <= 1000000000)) (PreH10 : (0 <= b)) (PreH11 : (b <= 1000000000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH16 : ((-1) <= d)) (PreH17 : (d <= 2)) (PreH18 : (0 <= nprime)) (PreH19 : (nprime <= (60 * (d + 1 ) ))) (PreH20 : (((@Zlength Z) (ps)) = nprime)) (PreH21 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  ((( &( "nprime" ) )) # Int  |-> ((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) ))
  **  (Int64Array.seg primes 0 ((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) ) ((@app Z) (((@app Z) (ps) (fs))) (fs_2)) )
  **  (Int64Array.seg_shape primes ((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) ) 256 )
  **  (IntArray.full arr n values )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z) (fs: (@list Z)) (fs_2: (@list Z))  (PreH1 : (AddFactorsResult ((Znth (n - 1 ) values 0) + d ) fs_2 )) (PreH2 : (0 <= ((@Zlength Z) (fs_2)))) (PreH3 : (((@Zlength Z) (fs_2)) <= 30)) (PreH4 : (AddFactorsResult ((Znth 0 values 0) + d ) fs )) (PreH5 : (0 <= ((@Zlength Z) (fs)))) (PreH6 : (((@Zlength Z) (fs)) <= 30)) (PreH7 : (d <= 1)) (PreH8 : (0 <= a)) (PreH9 : (a <= 1000000000)) (PreH10 : (0 <= b)) (PreH11 : (b <= 1000000000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH16 : ((-1) <= d)) (PreH17 : (d <= 2)) (PreH18 : (0 <= nprime)) (PreH19 : (nprime <= (60 * (d + 1 ) ))) (PreH20 : (((@Zlength Z) (ps)) = nprime)) (PreH21 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  ((( &( "nprime" ) )) # Int  |-> ((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) ))
  **  (Int64Array.seg primes 0 ((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) ) ((@app Z) (((@app Z) (ps) (fs))) (fs_2)) )
  **  (Int64Array.seg_shape primes ((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) ) 256 )
  **  (IntArray.full arr n values )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z)  (PreH1 : (d > 1)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= (60 * (d + 1 ) ))) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  ((( &( "best" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Int  |-> nprime)
  **  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition solver_safety_wit_13 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z)  (PreH1 : (d > 1)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= (60 * (d + 1 ) ))) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  ((( &( "best" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Int  |-> nprime)
  **  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z)  (PreH1 : (d > 1)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= (60 * (d + 1 ) ))) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  ((( &( "best" ) )) # Int64  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Int  |-> nprime)
  **  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition solver_safety_wit_15 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z)  (PreH1 : (d > 1)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= (60 * (d + 1 ) ))) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "nprime" ) )) # Int  |-> nprime)
  **  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (retval = 4611686018427387904)) (PreH4 : (i < nprime)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (0 <= i)) (PreH14 : (i <= nprime)) (PreH15 : (0 <= nprime)) (PreH16 : (nprime <= 180)) (PreH17 : (((@Zlength Z) (ps)) = nprime)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH19 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH20 : (0 <= best)) (PreH21 : (best <= 4611686018427387904)) (PreH22 : (BestPrefixCost values a b ps i best )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  ((( &( "r" ) )) # Int64  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nprime" ) )) # Int  |-> nprime)
  **  ((( &( "best" ) )) # Int64  |-> best)
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ False ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (0 <= i)) (PreH15 : (i <= nprime)) (PreH16 : (0 <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Z) (ps)) = nprime)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH20 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH21 : (0 <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nprime" ) )) # Int  |-> nprime)
  **  ((( &( "best" ) )) # Int64  |-> retval)
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_18 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (0 <= i)) (PreH15 : (i <= nprime)) (PreH16 : (0 <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Z) (ps)) = nprime)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH20 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH21 : (0 <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nprime" ) )) # Int  |-> nprime)
  **  ((( &( "best" ) )) # Int64  |-> retval)
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (0 <= i)) (PreH15 : (i <= nprime)) (PreH16 : (0 <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Z) (ps)) = nprime)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH20 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH21 : (0 <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nprime" ) )) # Int  |-> nprime)
  **  ((( &( "best" ) )) # Int64  |-> best)
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_20 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (0 <= i)) (PreH15 : (i <= nprime)) (PreH16 : (0 <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Z) (ps)) = nprime)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH20 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH21 : (0 <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nprime" ) )) # Int  |-> nprime)
  **  ((( &( "best" ) )) # Int64  |-> best)
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_21 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (retval = 4611686018427387904)) (PreH4 : (i < nprime)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (0 <= i)) (PreH14 : (i <= nprime)) (PreH15 : (0 <= nprime)) (PreH16 : (nprime <= 180)) (PreH17 : (((@Zlength Z) (ps)) = nprime)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH19 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH20 : (0 <= best)) (PreH21 : (best <= 4611686018427387904)) (PreH22 : (BestPrefixCost values a b ps i best )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nprime" ) )) # Int  |-> nprime)
  **  ((( &( "best" ) )) # Int64  |-> best)
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_22 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (retval = 4611686018427387904)) (PreH4 : (i < nprime)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (0 <= i)) (PreH14 : (i <= nprime)) (PreH15 : (0 <= nprime)) (PreH16 : (nprime <= 180)) (PreH17 : (((@Zlength Z) (ps)) = nprime)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH19 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH20 : (0 <= best)) (PreH21 : (best <= 4611686018427387904)) (PreH22 : (BestPrefixCost values a b ps i best )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nprime" ) )) # Int  |-> nprime)
  **  ((( &( "best" ) )) # Int64  |-> best)
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  (IntArray.full arr n values )
  **  (Int64Array.full_shape primes 256 )
|--
  EX (ps: (@list Z)) ,
  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) <= 2) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (60 * ((-1) + 1 ) )) ”
  &&  “ (((@Zlength Z) (ps)) = 0) ”
  &&  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) (-1) ps ) ”
  &&  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 0 ps )
  **  (Int64Array.seg_shape primes 0 256 )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (primes: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  (Int64Array.full_shape primes 256 )
|--
  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) (-1) (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  (Int64Array.seg_shape primes 0 256 )
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (primes: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  (Int64Array.full_shape primes 256 )
|--
  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) (-1) (@nil Z) ) ”
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (primes: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  (Int64Array.full_shape primes 256 )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
.

Definition solver_entail_wit_1_split_goal_spatial :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (primes: Z)  (PreH1 : (0 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (0 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((2 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  (Int64Array.full_shape primes 256 )
|--
  (Int64Array.seg_shape primes 0 256 )
.

Definition solver_entail_wit_2 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z) (fs: (@list Z)) (fs_2: (@list Z))  (PreH1 : (AddFactorsResult ((Znth (n - 1 ) values 0) + d ) fs_2 )) (PreH2 : (0 <= ((@Zlength Z) (fs_2)))) (PreH3 : (((@Zlength Z) (fs_2)) <= 30)) (PreH4 : (AddFactorsResult ((Znth 0 values 0) + d ) fs )) (PreH5 : (0 <= ((@Zlength Z) (fs)))) (PreH6 : (((@Zlength Z) (fs)) <= 30)) (PreH7 : (d <= 1)) (PreH8 : (0 <= a)) (PreH9 : (a <= 1000000000)) (PreH10 : (0 <= b)) (PreH11 : (b <= 1000000000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH16 : ((-1) <= d)) (PreH17 : (d <= 2)) (PreH18 : (0 <= nprime)) (PreH19 : (nprime <= (60 * (d + 1 ) ))) (PreH20 : (((@Zlength Z) (ps)) = nprime)) (PreH21 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (Int64Array.seg primes 0 ((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) ) ((@app Z) (((@app Z) (ps) (fs))) (fs_2)) )
  **  (Int64Array.seg_shape primes ((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) ) 256 )
  **  (IntArray.full arr n values )
|--
  EX (ps_2: (@list Z)) ,
  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ ((-1) <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= 2) ”
  &&  “ (0 <= ((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) )) ”
  &&  “ (((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) ) <= (60 * ((d + 1 ) + 1 ) )) ”
  &&  “ (((@Zlength Z) (ps_2)) = ((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) )) ”
  &&  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) (d + 1 ) ps_2 ) ”
  &&  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 ((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) ) ps_2 )
  **  (Int64Array.seg_shape primes ((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) ) 256 )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (d: Z) (nprime: Z) (fs: (@list Z)) (fs_2: (@list Z))  (PreH1 : (AddFactorsResult ((Znth (n - 1 ) values 0) + d ) fs_2 )) (PreH2 : (0 <= ((@Zlength Z) (fs_2)))) (PreH3 : (((@Zlength Z) (fs_2)) <= 30)) (PreH4 : (AddFactorsResult ((Znth 0 values 0) + d ) fs )) (PreH5 : (0 <= ((@Zlength Z) (fs)))) (PreH6 : (((@Zlength Z) (fs)) <= 30)) (PreH7 : (d <= 1)) (PreH8 : (0 <= a)) (PreH9 : (a <= 1000000000)) (PreH10 : (0 <= b)) (PreH11 : (b <= 1000000000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH16 : ((-1) <= d)) (PreH17 : (d <= 2)) (PreH18 : (0 <= nprime)) (PreH19 : (nprime <= (60 * (d + 1 ) ))) (PreH20 : (((@Zlength Z) (ps)) = nprime)) (PreH21 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  TT && emp 
|--
  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) (d + 1 ) ((@app Z) (((@app Z) (ps) (fs))) (fs_2)) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@app Z) (ps) (fs))) (fs_2)))) = ((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (d: Z) (nprime: Z) (fs: (@list Z)) (fs_2: (@list Z))  (PreH1 : (AddFactorsResult ((Znth (n - 1 ) values 0) + d ) fs_2 )) (PreH2 : (0 <= ((@Zlength Z) (fs_2)))) (PreH3 : (((@Zlength Z) (fs_2)) <= 30)) (PreH4 : (AddFactorsResult ((Znth 0 values 0) + d ) fs )) (PreH5 : (0 <= ((@Zlength Z) (fs)))) (PreH6 : (((@Zlength Z) (fs)) <= 30)) (PreH7 : (d <= 1)) (PreH8 : (0 <= a)) (PreH9 : (a <= 1000000000)) (PreH10 : (0 <= b)) (PreH11 : (b <= 1000000000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH16 : ((-1) <= d)) (PreH17 : (d <= 2)) (PreH18 : (0 <= nprime)) (PreH19 : (nprime <= (60 * (d + 1 ) ))) (PreH20 : (((@Zlength Z) (ps)) = nprime)) (PreH21 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) (d + 1 ) ((@app Z) (((@app Z) (ps) (fs))) (fs_2)) )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (d: Z) (nprime: Z) (fs: (@list Z)) (fs_2: (@list Z))  (PreH1 : (AddFactorsResult ((Znth (n - 1 ) values 0) + d ) fs_2 )) (PreH2 : (0 <= ((@Zlength Z) (fs_2)))) (PreH3 : (((@Zlength Z) (fs_2)) <= 30)) (PreH4 : (AddFactorsResult ((Znth 0 values 0) + d ) fs )) (PreH5 : (0 <= ((@Zlength Z) (fs)))) (PreH6 : (((@Zlength Z) (fs)) <= 30)) (PreH7 : (d <= 1)) (PreH8 : (0 <= a)) (PreH9 : (a <= 1000000000)) (PreH10 : (0 <= b)) (PreH11 : (b <= 1000000000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH16 : ((-1) <= d)) (PreH17 : (d <= 2)) (PreH18 : (0 <= nprime)) (PreH19 : (nprime <= (60 * (d + 1 ) ))) (PreH20 : (((@Zlength Z) (ps)) = nprime)) (PreH21 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (((@Zlength Z) (((@app Z) (((@app Z) (ps) (fs))) (fs_2)))) = ((nprime + ((@Zlength Z) (fs)) ) + ((@Zlength Z) (fs_2)) ))
.

Definition solver_entail_wit_3 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z)  (PreH1 : (d > 1)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= (60 * (d + 1 ) ))) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  EX (ps_2: (@list Z)) ,
  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= nprime) ”
  &&  “ (0 <= nprime) ”
  &&  “ (nprime <= 180) ”
  &&  “ (((@Zlength Z) (ps_2)) = nprime) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps_2 0))) ”
  &&  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps_2 ) ”
  &&  “ (0 <= (Z.shiftl 1 62)) ”
  &&  “ ((Z.shiftl 1 62) <= 4611686018427387904) ”
  &&  “ (BestPrefixCost values a b ps_2 0 (Z.shiftl 1 62) ) ”
  &&  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps_2 )
  **  (Int64Array.seg_shape primes nprime 256 )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (d: Z) (nprime: Z)  (PreH1 : (d > 1)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= (60 * (d + 1 ) ))) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  TT && emp 
|--
  “ (BestPrefixCost values a b ps 0 (Z.shiftl 1 62) ) ”
  &&  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0))) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (d: Z) (nprime: Z)  (PreH1 : (d > 1)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= (60 * (d + 1 ) ))) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (BestPrefixCost values a b ps 0 (Z.shiftl 1 62) )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (d: Z) (nprime: Z)  (PreH1 : (d > 1)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= (60 * (d + 1 ) ))) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (d: Z) (nprime: Z)  (PreH1 : (d > 1)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= (60 * (d + 1 ) ))) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))
.

Definition solver_entail_wit_4_1 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (0 <= i)) (PreH15 : (i <= nprime)) (PreH16 : (0 <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Z) (ps)) = nprime)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH20 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH21 : (0 <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  EX (ps_2: (@list Z)) ,
  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= nprime) ”
  &&  “ (0 <= nprime) ”
  &&  “ (nprime <= 180) ”
  &&  “ (((@Zlength Z) (ps_2)) = nprime) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps_2 0))) ”
  &&  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 4611686018427387904) ”
  &&  “ (BestPrefixCost values a b ps_2 (i + 1 ) retval ) ”
  &&  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps_2 )
  **  (Int64Array.seg_shape primes nprime 256 )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (0 <= i)) (PreH15 : (i <= nprime)) (PreH16 : (0 <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Z) (ps)) = nprime)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH20 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH21 : (0 <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best )),
  TT && emp 
|--
  “ (BestPrefixCost values a b ps (i + 1 ) retval ) ”
  &&  emp
).

Definition solver_entail_wit_4_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (0 <= i)) (PreH15 : (i <= nprime)) (PreH16 : (0 <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Z) (ps)) = nprime)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH20 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH21 : (0 <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best )),
  (BestPrefixCost values a b ps (i + 1 ) retval )
.

Definition solver_entail_wit_4_2 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (0 <= i)) (PreH15 : (i <= nprime)) (PreH16 : (0 <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Z) (ps)) = nprime)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH20 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH21 : (0 <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  EX (ps_2: (@list Z)) ,
  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= nprime) ”
  &&  “ (0 <= nprime) ”
  &&  “ (nprime <= 180) ”
  &&  “ (((@Zlength Z) (ps_2)) = nprime) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps_2 0))) ”
  &&  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps_2 ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4611686018427387904) ”
  &&  “ (BestPrefixCost values a b ps_2 (i + 1 ) best ) ”
  &&  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps_2 )
  **  (Int64Array.seg_shape primes nprime 256 )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (0 <= i)) (PreH15 : (i <= nprime)) (PreH16 : (0 <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Z) (ps)) = nprime)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH20 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH21 : (0 <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best )),
  TT && emp 
|--
  “ (BestPrefixCost values a b ps (i + 1 ) best ) ”
  &&  emp
).

Definition solver_entail_wit_4_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 2000000000000000)) (PreH5 : (i < nprime)) (PreH6 : (0 <= a)) (PreH7 : (a <= 1000000000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 1000000000)) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000000)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH14 : (0 <= i)) (PreH15 : (i <= nprime)) (PreH16 : (0 <= nprime)) (PreH17 : (nprime <= 180)) (PreH18 : (((@Zlength Z) (ps)) = nprime)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH20 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH21 : (0 <= best)) (PreH22 : (best <= 4611686018427387904)) (PreH23 : (BestPrefixCost values a b ps i best )),
  (BestPrefixCost values a b ps (i + 1 ) best )
.

Definition solver_entail_wit_4_3 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (retval = 4611686018427387904)) (PreH4 : (i < nprime)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (0 <= i)) (PreH14 : (i <= nprime)) (PreH15 : (0 <= nprime)) (PreH16 : (nprime <= 180)) (PreH17 : (((@Zlength Z) (ps)) = nprime)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH19 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH20 : (0 <= best)) (PreH21 : (best <= 4611686018427387904)) (PreH22 : (BestPrefixCost values a b ps i best )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  EX (ps_2: (@list Z)) ,
  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= nprime) ”
  &&  “ (0 <= nprime) ”
  &&  “ (nprime <= 180) ”
  &&  “ (((@Zlength Z) (ps_2)) = nprime) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps_2 0))) ”
  &&  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps_2 ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4611686018427387904) ”
  &&  “ (BestPrefixCost values a b ps_2 (i + 1 ) best ) ”
  &&  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps_2 )
  **  (Int64Array.seg_shape primes nprime 256 )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (retval = 4611686018427387904)) (PreH4 : (i < nprime)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (0 <= i)) (PreH14 : (i <= nprime)) (PreH15 : (0 <= nprime)) (PreH16 : (nprime <= 180)) (PreH17 : (((@Zlength Z) (ps)) = nprime)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH19 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH20 : (0 <= best)) (PreH21 : (best <= 4611686018427387904)) (PreH22 : (BestPrefixCost values a b ps i best )),
  TT && emp 
|--
  “ (BestPrefixCost values a b ps (i + 1 ) best ) ”
  &&  emp
).

Definition solver_entail_wit_4_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (CostForPrime values a b (Znth (i - 0 ) ps 0) retval )) (PreH3 : (retval = 4611686018427387904)) (PreH4 : (i < nprime)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : (0 <= i)) (PreH14 : (i <= nprime)) (PreH15 : (0 <= nprime)) (PreH16 : (nprime <= 180)) (PreH17 : (((@Zlength Z) (ps)) = nprime)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH19 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH20 : (0 <= best)) (PreH21 : (best <= 4611686018427387904)) (PreH22 : (BestPrefixCost values a b ps i best )),
  (BestPrefixCost values a b ps (i + 1 ) best )
.

Definition solver_entail_wit_5 :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z)  (PreH1 : (0 <= nprime)) (PreH2 : (nprime <= 256)) (PreH3 : (i >= nprime)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (0 <= i)) (PreH13 : (i <= nprime)) (PreH14 : (0 <= nprime)) (PreH15 : (nprime <= 180)) (PreH16 : (((@Zlength Z) (ps)) = nprime)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH18 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH19 : (0 <= best)) (PreH20 : (best <= 4611686018427387904)) (PreH21 : (BestPrefixCost values a b ps i best )),
  (Int64Array.full_shape primes 256 )
  **  (IntArray.full arr n values )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= nprime) ”
  &&  “ (nprime <= 180) ”
  &&  “ (Spec a b values best ) ”
  &&  (IntArray.full arr n values )
  **  (Int64Array.full_shape primes 256 )
) \/
(
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z)  (PreH1 : (0 <= nprime)) (PreH2 : (nprime <= 256)) (PreH3 : (i >= nprime)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (0 <= i)) (PreH13 : (i <= nprime)) (PreH14 : (0 <= nprime)) (PreH15 : (nprime <= 180)) (PreH16 : (((@Zlength Z) (ps)) = nprime)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH18 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH19 : (0 <= best)) (PreH20 : (best <= 4611686018427387904)) (PreH21 : (BestPrefixCost values a b ps i best )),
  TT && emp 
|--
  “ (Spec a b values best ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (a: Z) (b: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z)  (PreH1 : (0 <= nprime)) (PreH2 : (nprime <= 256)) (PreH3 : (i >= nprime)) (PreH4 : (0 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 1000000000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000000)) (PreH10 : (n = ((@Zlength Z) (values)))) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (0 <= i)) (PreH13 : (i <= nprime)) (PreH14 : (0 <= nprime)) (PreH15 : (nprime <= 180)) (PreH16 : (((@Zlength Z) (ps)) = nprime)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH18 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH19 : (0 <= best)) (PreH20 : (best <= 4611686018427387904)) (PreH21 : (BestPrefixCost values a b ps i best )),
  (Spec a b values best )
.

Definition solver_return_wit_1 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (nprime: Z) (best: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (0 <= nprime)) (PreH5 : (nprime <= 180)) (PreH6 : (Spec a b values best )),
  (IntArray.full arr n values )
  **  (Int64Array.full_shape primes 256 )
|--
  “ (Spec a b values best ) ”
  &&  (IntArray.full arr n values )
  **  (Int64Array.full_shape primes 256 )
.

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z)  (PreH1 : (d <= 1)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= (60 * (d + 1 ) ))) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (d <= 1) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ ((-1) <= d) ”
  &&  “ (d <= 2) ”
  &&  “ (0 <= nprime) ”
  &&  “ (nprime <= (60 * (d + 1 ) )) ”
  &&  “ (((@Zlength Z) (ps)) = nprime) ”
  &&  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps ) ”
  &&  (((arr + (0 * sizeof(INT)))) # Int  |-> (Znth 0 values 0))
  **  (IntArray.missing_i arr 0 0 n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
.

Definition solver_partial_solve_wit_2 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z)  (PreH1 : (d <= 1)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : ((-1) <= d)) (PreH11 : (d <= 2)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= (60 * (d + 1 ) ))) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (((Znth 0 values 0) + d ) = ((Znth 0 values 0) + d )) ”
  &&  “ (1 <= ((Znth 0 values 0) + d )) ”
  &&  “ (((Znth 0 values 0) + d ) <= 1000000001) ”
  &&  “ (0 <= nprime) ”
  &&  “ (nprime <= 200) ”
  &&  “ (((@Zlength Z) (ps)) = nprime) ”
  &&  “ (d <= 1) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ ((-1) <= d) ”
  &&  “ (d <= 2) ”
  &&  “ (0 <= nprime) ”
  &&  “ (nprime <= (60 * (d + 1 ) )) ”
  &&  “ (((@Zlength Z) (ps)) = nprime) ”
  &&  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps ) ”
  &&  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
  **  (IntArray.full arr n values )
.

Definition solver_partial_solve_wit_3 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z) (fs: (@list Z))  (PreH1 : (AddFactorsResult ((Znth 0 values 0) + d ) fs )) (PreH2 : (0 <= ((@Zlength Z) (fs)))) (PreH3 : (((@Zlength Z) (fs)) <= 30)) (PreH4 : (d <= 1)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : ((-1) <= d)) (PreH14 : (d <= 2)) (PreH15 : (0 <= nprime)) (PreH16 : (nprime <= (60 * (d + 1 ) ))) (PreH17 : (((@Zlength Z) (ps)) = nprime)) (PreH18 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (Int64Array.seg primes 0 (nprime + ((@Zlength Z) (fs)) ) ((@app Z) (ps) (fs)) )
  **  (Int64Array.seg_shape primes (nprime + ((@Zlength Z) (fs)) ) 256 )
  **  (IntArray.full arr n values )
|--
  “ (AddFactorsResult ((Znth 0 values 0) + d ) fs ) ”
  &&  “ (0 <= ((@Zlength Z) (fs))) ”
  &&  “ (((@Zlength Z) (fs)) <= 30) ”
  &&  “ (d <= 1) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ ((-1) <= d) ”
  &&  “ (d <= 2) ”
  &&  “ (0 <= nprime) ”
  &&  “ (nprime <= (60 * (d + 1 ) )) ”
  &&  “ (((@Zlength Z) (ps)) = nprime) ”
  &&  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps ) ”
  &&  (((arr + ((n - 1 ) * sizeof(INT)))) # Int  |-> (Znth (n - 1 ) values 0))
  **  (IntArray.missing_i arr (n - 1 ) 0 n values )
  **  (Int64Array.seg primes 0 (nprime + ((@Zlength Z) (fs)) ) ((@app Z) (ps) (fs)) )
  **  (Int64Array.seg_shape primes (nprime + ((@Zlength Z) (fs)) ) 256 )
.

Definition solver_partial_solve_wit_4_pure :=
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z) (fs: (@list Z))  (PreH1 : (AddFactorsResult ((Znth 0 values 0) + d ) fs )) (PreH2 : (0 <= ((@Zlength Z) (fs)))) (PreH3 : (((@Zlength Z) (fs)) <= 30)) (PreH4 : (d <= 1)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : ((-1) <= d)) (PreH14 : (d <= 2)) (PreH15 : (0 <= nprime)) (PreH16 : (nprime <= (60 * (d + 1 ) ))) (PreH17 : (((@Zlength Z) (ps)) = nprime)) (PreH18 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (IntArray.full arr n values )
  **  ((( &( "nprime" ) )) # Int  |-> (nprime + ((@Zlength Z) (fs)) ))
  **  (Int64Array.seg primes 0 (nprime + ((@Zlength Z) (fs)) ) ((@app Z) (ps) (fs)) )
  **  (Int64Array.seg_shape primes (nprime + ((@Zlength Z) (fs)) ) 256 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (((@Zlength Z) (((@app Z) (ps) (fs)))) = (nprime + ((@Zlength Z) (fs)) )) ”
) \/
(
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z) (fs: (@list Z))  (PreH1 : (b <= INT64_MAX)) (PreH2 : (a <= INT64_MAX)) (PreH3 : (b >= INT64_MIN)) (PreH4 : (a >= INT64_MIN)) (PreH5 : (d <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((nprime + ((@Zlength Z) (fs)) ) <= INT_MAX)) (PreH8 : (d >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((nprime + ((@Zlength Z) (fs)) ) >= INT_MIN)) (PreH11 : (AddFactorsResult ((Znth 0 values 0) + d ) fs )) (PreH12 : (0 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 30)) (PreH14 : (d <= 1)) (PreH15 : (0 <= a)) (PreH16 : (a <= 1000000000)) (PreH17 : (0 <= b)) (PreH18 : (b <= 1000000000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 1000000)) (PreH21 : (n = ((@Zlength Z) (values)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : ((-1) <= d)) (PreH24 : (d <= 2)) (PreH25 : (0 <= nprime)) (PreH26 : (nprime <= (60 * (d + 1 ) ))) (PreH27 : (((@Zlength Z) (ps)) = nprime)) (PreH28 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (IntArray.full arr n values )
  **  ((( &( "nprime" ) )) # Int  |-> (nprime + ((@Zlength Z) (fs)) ))
  **  (Int64Array.seg primes 0 (nprime + ((@Zlength Z) (fs)) ) ((@app Z) (ps) (fs)) )
  **  (Int64Array.seg_shape primes (nprime + ((@Zlength Z) (fs)) ) 256 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (((@Zlength Z) (((@app Z) (ps) (fs)))) = (nprime + ((@Zlength Z) (fs)) )) ”
).

Definition solver_partial_solve_wit_4_pure_split_goal_1 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z) (fs: (@list Z))  (PreH1 : (b <= INT64_MAX)) (PreH2 : (a <= INT64_MAX)) (PreH3 : (b >= INT64_MIN)) (PreH4 : (a >= INT64_MIN)) (PreH5 : (d <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((nprime + ((@Zlength Z) (fs)) ) <= INT_MAX)) (PreH8 : (d >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((nprime + ((@Zlength Z) (fs)) ) >= INT_MIN)) (PreH11 : (AddFactorsResult ((Znth 0 values 0) + d ) fs )) (PreH12 : (0 <= ((@Zlength Z) (fs)))) (PreH13 : (((@Zlength Z) (fs)) <= 30)) (PreH14 : (d <= 1)) (PreH15 : (0 <= a)) (PreH16 : (a <= 1000000000)) (PreH17 : (0 <= b)) (PreH18 : (b <= 1000000000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 1000000)) (PreH21 : (n = ((@Zlength Z) (values)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : ((-1) <= d)) (PreH24 : (d <= 2)) (PreH25 : (0 <= nprime)) (PreH26 : (nprime <= (60 * (d + 1 ) ))) (PreH27 : (((@Zlength Z) (ps)) = nprime)) (PreH28 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (IntArray.full arr n values )
  **  ((( &( "nprime" ) )) # Int  |-> (nprime + ((@Zlength Z) (fs)) ))
  **  (Int64Array.seg primes 0 (nprime + ((@Zlength Z) (fs)) ) ((@app Z) (ps) (fs)) )
  **  (Int64Array.seg_shape primes (nprime + ((@Zlength Z) (fs)) ) 256 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "primes" ) )) # Ptr  |-> primes)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (((@Zlength Z) (((@app Z) (ps) (fs)))) = (nprime + ((@Zlength Z) (fs)) )) ”
.

Definition solver_partial_solve_wit_4_aux :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (d: Z) (nprime: Z) (fs: (@list Z))  (PreH1 : (AddFactorsResult ((Znth 0 values 0) + d ) fs )) (PreH2 : (0 <= ((@Zlength Z) (fs)))) (PreH3 : (((@Zlength Z) (fs)) <= 30)) (PreH4 : (d <= 1)) (PreH5 : (0 <= a)) (PreH6 : (a <= 1000000000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 1000000000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000)) (PreH11 : (n = ((@Zlength Z) (values)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH13 : ((-1) <= d)) (PreH14 : (d <= 2)) (PreH15 : (0 <= nprime)) (PreH16 : (nprime <= (60 * (d + 1 ) ))) (PreH17 : (((@Zlength Z) (ps)) = nprime)) (PreH18 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 (nprime + ((@Zlength Z) (fs)) ) ((@app Z) (ps) (fs)) )
  **  (Int64Array.seg_shape primes (nprime + ((@Zlength Z) (fs)) ) 256 )
|--
  “ (((Znth (n - 1 ) values 0) + d ) = ((Znth (n - 1 ) values 0) + d )) ”
  &&  “ (1 <= ((Znth (n - 1 ) values 0) + d )) ”
  &&  “ (((Znth (n - 1 ) values 0) + d ) <= 1000000001) ”
  &&  “ (0 <= (nprime + ((@Zlength Z) (fs)) )) ”
  &&  “ ((nprime + ((@Zlength Z) (fs)) ) <= 200) ”
  &&  “ (((@Zlength Z) (((@app Z) (ps) (fs)))) = (nprime + ((@Zlength Z) (fs)) )) ”
  &&  “ (AddFactorsResult ((Znth 0 values 0) + d ) fs ) ”
  &&  “ (0 <= ((@Zlength Z) (fs))) ”
  &&  “ (((@Zlength Z) (fs)) <= 30) ”
  &&  “ (d <= 1) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ ((-1) <= d) ”
  &&  “ (d <= 2) ”
  &&  “ (0 <= nprime) ”
  &&  “ (nprime <= (60 * (d + 1 ) )) ”
  &&  “ (((@Zlength Z) (ps)) = nprime) ”
  &&  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) d ps ) ”
  &&  (Int64Array.seg primes 0 (nprime + ((@Zlength Z) (fs)) ) ((@app Z) (ps) (fs)) )
  **  (Int64Array.seg_shape primes (nprime + ((@Zlength Z) (fs)) ) 256 )
  **  (IntArray.full arr n values )
.

Definition solver_partial_solve_wit_4 := solver_partial_solve_wit_4_pure -> solver_partial_solve_wit_4_aux.

Definition solver_partial_solve_wit_5 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z)  (PreH1 : (i < nprime)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= nprime)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= 180)) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH16 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH17 : (0 <= best)) (PreH18 : (best <= 4611686018427387904)) (PreH19 : (BestPrefixCost values a b ps i best )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (i < nprime) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= nprime) ”
  &&  “ (0 <= nprime) ”
  &&  “ (nprime <= 180) ”
  &&  “ (((@Zlength Z) (ps)) = nprime) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0))) ”
  &&  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4611686018427387904) ”
  &&  “ (BestPrefixCost values a b ps i best ) ”
  &&  (((primes + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) ps 0))
  **  (Int64Array.missing_i primes i 0 nprime ps )
  **  (IntArray.full arr n values )
  **  (Int64Array.seg_shape primes nprime 256 )
.

Definition solver_partial_solve_wit_6 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z)  (PreH1 : (i < nprime)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= nprime)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= 180)) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH16 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH17 : (0 <= best)) (PreH18 : (best <= 4611686018427387904)) (PreH19 : (BestPrefixCost values a b ps i best )),
  (Int64Array.seg primes 0 nprime ps )
  **  (IntArray.full arr n values )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((2 <= (Znth i_2 values 0)) /\ ((Znth i_2 values 0) <= 1000000000))) ”
  &&  “ (2 <= (Znth (i - 0 ) ps 0)) ”
  &&  “ (i < nprime) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= nprime) ”
  &&  “ (0 <= nprime) ”
  &&  “ (nprime <= 180) ”
  &&  “ (((@Zlength Z) (ps)) = nprime) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0))) ”
  &&  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4611686018427387904) ”
  &&  “ (BestPrefixCost values a b ps i best ) ”
  &&  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
.

Definition solver_partial_solve_wit_7 :=
forall (values: (@list Z)) (arr: Z) (n: Z) (a: Z) (b: Z) (primes: Z) (ps: (@list Z)) (i: Z) (nprime: Z) (best: Z)  (PreH1 : (i >= nprime)) (PreH2 : (0 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (0 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= nprime)) (PreH12 : (0 <= nprime)) (PreH13 : (nprime <= 180)) (PreH14 : (((@Zlength Z) (ps)) = nprime)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0)))) (PreH16 : (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps )) (PreH17 : (0 <= best)) (PreH18 : (best <= 4611686018427387904)) (PreH19 : (BestPrefixCost values a b ps i best )),
  (IntArray.full arr n values )
  **  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (0 <= nprime) ”
  &&  “ (nprime <= 256) ”
  &&  “ (i >= nprime) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((2 <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= nprime) ”
  &&  “ (0 <= nprime) ”
  &&  “ (nprime <= 180) ”
  &&  “ (((@Zlength Z) (ps)) = nprime) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < nprime)) -> (2 <= (Znth j ps 0))) ”
  &&  “ (CandidateCoverage (Znth 0 values 0) (Znth (n - 1 ) values 0) 2 ps ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4611686018427387904) ”
  &&  “ (BestPrefixCost values a b ps i best ) ”
  &&  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
  **  (IntArray.full arr n values )
.

Definition solver_which_implies_wit_1 :=
(
forall (ps: (@list Z)) (nprime: Z) (primes: Z)  (PreH1 : (0 <= nprime)) (PreH2 : (nprime <= 256)),
  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  “ (0 <= nprime) ”
  &&  “ (nprime <= 256) ”
  &&  (Int64Array.full_shape primes 256 )
) \/
(
forall (ps: (@list Z)) (nprime: Z) (primes: Z)  (PreH1 : (0 <= nprime)) (PreH2 : (nprime <= 256)),
  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  (Int64Array.full_shape primes 256 )
).

Definition solver_which_implies_wit_1_split_goal_spatial :=
forall (ps: (@list Z)) (nprime: Z) (primes: Z)  (PreH1 : (0 <= nprime)) (PreH2 : (nprime <= 256)),
  (Int64Array.seg primes 0 nprime ps )
  **  (Int64Array.seg_shape primes nprime 256 )
|--
  (Int64Array.full_shape primes 256 )
.

Module Type VC_Correct.


Axiom proof_of_add_factors_safety_wit_1 : add_factors_safety_wit_1.
Axiom proof_of_add_factors_safety_wit_2 : add_factors_safety_wit_2.
Axiom proof_of_add_factors_safety_wit_3 : add_factors_safety_wit_3.
Axiom proof_of_add_factors_safety_wit_4 : add_factors_safety_wit_4.
Axiom proof_of_add_factors_safety_wit_5 : add_factors_safety_wit_5.
Axiom proof_of_add_factors_safety_wit_6 : add_factors_safety_wit_6.
Axiom proof_of_add_factors_safety_wit_7 : add_factors_safety_wit_7.
Axiom proof_of_add_factors_safety_wit_8 : add_factors_safety_wit_8.
Axiom proof_of_add_factors_safety_wit_9 : add_factors_safety_wit_9.
Axiom proof_of_add_factors_safety_wit_10 : add_factors_safety_wit_10.
Axiom proof_of_add_factors_safety_wit_11 : add_factors_safety_wit_11.
Axiom proof_of_add_factors_safety_wit_12 : add_factors_safety_wit_12.
Axiom proof_of_add_factors_safety_wit_13 : add_factors_safety_wit_13.
Axiom proof_of_add_factors_safety_wit_14 : add_factors_safety_wit_14.
Axiom proof_of_add_factors_safety_wit_15 : add_factors_safety_wit_15.
Axiom proof_of_add_factors_safety_wit_16 : add_factors_safety_wit_16.
Axiom proof_of_add_factors_safety_wit_17 : add_factors_safety_wit_17.
Axiom proof_of_add_factors_safety_wit_18 : add_factors_safety_wit_18.
Axiom proof_of_add_factors_safety_wit_19 : add_factors_safety_wit_19.
Axiom proof_of_add_factors_safety_wit_20 : add_factors_safety_wit_20.
Axiom proof_of_add_factors_entail_wit_1 : add_factors_entail_wit_1.
Axiom proof_of_add_factors_entail_wit_2 : add_factors_entail_wit_2.
Axiom proof_of_add_factors_entail_wit_3_1 : add_factors_entail_wit_3_1.
Axiom proof_of_add_factors_entail_wit_3_2 : add_factors_entail_wit_3_2.
Axiom proof_of_add_factors_entail_wit_4 : add_factors_entail_wit_4.
Axiom proof_of_add_factors_entail_wit_5_1 : add_factors_entail_wit_5_1.
Axiom proof_of_add_factors_entail_wit_5_2 : add_factors_entail_wit_5_2.
Axiom proof_of_add_factors_return_wit_1 : add_factors_return_wit_1.
Axiom proof_of_add_factors_return_wit_2 : add_factors_return_wit_2.
Axiom proof_of_add_factors_partial_solve_wit_1 : add_factors_partial_solve_wit_1.
Axiom proof_of_add_factors_partial_solve_wit_2 : add_factors_partial_solve_wit_2.
Axiom proof_of_add_factors_partial_solve_wit_3 : add_factors_partial_solve_wit_3.
Axiom proof_of_add_factors_partial_solve_wit_4 : add_factors_partial_solve_wit_4.
Axiom proof_of_add_factors_partial_solve_wit_5_pure : add_factors_partial_solve_wit_5_pure.
Axiom proof_of_add_factors_partial_solve_wit_5 : add_factors_partial_solve_wit_5.
Axiom proof_of_add_factors_which_implies_wit_1 : add_factors_which_implies_wit_1.
Axiom proof_of_add_factors_which_implies_wit_2 : add_factors_which_implies_wit_2.
Axiom proof_of_cost_for_prime_safety_wit_1 : cost_for_prime_safety_wit_1.
Axiom proof_of_cost_for_prime_safety_wit_2 : cost_for_prime_safety_wit_2.
Axiom proof_of_cost_for_prime_safety_wit_3 : cost_for_prime_safety_wit_3.
Axiom proof_of_cost_for_prime_safety_wit_4 : cost_for_prime_safety_wit_4.
Axiom proof_of_cost_for_prime_safety_wit_5 : cost_for_prime_safety_wit_5.
Axiom proof_of_cost_for_prime_safety_wit_6 : cost_for_prime_safety_wit_6.
Axiom proof_of_cost_for_prime_safety_wit_7 : cost_for_prime_safety_wit_7.
Axiom proof_of_cost_for_prime_safety_wit_8 : cost_for_prime_safety_wit_8.
Axiom proof_of_cost_for_prime_safety_wit_9 : cost_for_prime_safety_wit_9.
Axiom proof_of_cost_for_prime_safety_wit_10 : cost_for_prime_safety_wit_10.
Axiom proof_of_cost_for_prime_safety_wit_11 : cost_for_prime_safety_wit_11.
Axiom proof_of_cost_for_prime_safety_wit_12 : cost_for_prime_safety_wit_12.
Axiom proof_of_cost_for_prime_safety_wit_13 : cost_for_prime_safety_wit_13.
Axiom proof_of_cost_for_prime_safety_wit_14 : cost_for_prime_safety_wit_14.
Axiom proof_of_cost_for_prime_safety_wit_15 : cost_for_prime_safety_wit_15.
Axiom proof_of_cost_for_prime_safety_wit_16 : cost_for_prime_safety_wit_16.
Axiom proof_of_cost_for_prime_safety_wit_17 : cost_for_prime_safety_wit_17.
Axiom proof_of_cost_for_prime_safety_wit_18 : cost_for_prime_safety_wit_18.
Axiom proof_of_cost_for_prime_safety_wit_19 : cost_for_prime_safety_wit_19.
Axiom proof_of_cost_for_prime_safety_wit_20 : cost_for_prime_safety_wit_20.
Axiom proof_of_cost_for_prime_safety_wit_21 : cost_for_prime_safety_wit_21.
Axiom proof_of_cost_for_prime_safety_wit_22 : cost_for_prime_safety_wit_22.
Axiom proof_of_cost_for_prime_safety_wit_23 : cost_for_prime_safety_wit_23.
Axiom proof_of_cost_for_prime_safety_wit_24 : cost_for_prime_safety_wit_24.
Axiom proof_of_cost_for_prime_safety_wit_25 : cost_for_prime_safety_wit_25.
Axiom proof_of_cost_for_prime_safety_wit_26 : cost_for_prime_safety_wit_26.
Axiom proof_of_cost_for_prime_safety_wit_27 : cost_for_prime_safety_wit_27.
Axiom proof_of_cost_for_prime_safety_wit_28 : cost_for_prime_safety_wit_28.
Axiom proof_of_cost_for_prime_safety_wit_29 : cost_for_prime_safety_wit_29.
Axiom proof_of_cost_for_prime_safety_wit_30 : cost_for_prime_safety_wit_30.
Axiom proof_of_cost_for_prime_safety_wit_31 : cost_for_prime_safety_wit_31.
Axiom proof_of_cost_for_prime_safety_wit_32 : cost_for_prime_safety_wit_32.
Axiom proof_of_cost_for_prime_safety_wit_33 : cost_for_prime_safety_wit_33.
Axiom proof_of_cost_for_prime_safety_wit_34 : cost_for_prime_safety_wit_34.
Axiom proof_of_cost_for_prime_safety_wit_35 : cost_for_prime_safety_wit_35.
Axiom proof_of_cost_for_prime_safety_wit_36 : cost_for_prime_safety_wit_36.
Axiom proof_of_cost_for_prime_safety_wit_37 : cost_for_prime_safety_wit_37.
Axiom proof_of_cost_for_prime_safety_wit_38 : cost_for_prime_safety_wit_38.
Axiom proof_of_cost_for_prime_safety_wit_39 : cost_for_prime_safety_wit_39.
Axiom proof_of_cost_for_prime_safety_wit_40 : cost_for_prime_safety_wit_40.
Axiom proof_of_cost_for_prime_safety_wit_41 : cost_for_prime_safety_wit_41.
Axiom proof_of_cost_for_prime_safety_wit_42 : cost_for_prime_safety_wit_42.
Axiom proof_of_cost_for_prime_safety_wit_43 : cost_for_prime_safety_wit_43.
Axiom proof_of_cost_for_prime_safety_wit_44 : cost_for_prime_safety_wit_44.
Axiom proof_of_cost_for_prime_safety_wit_45 : cost_for_prime_safety_wit_45.
Axiom proof_of_cost_for_prime_safety_wit_46 : cost_for_prime_safety_wit_46.
Axiom proof_of_cost_for_prime_safety_wit_47 : cost_for_prime_safety_wit_47.
Axiom proof_of_cost_for_prime_safety_wit_48 : cost_for_prime_safety_wit_48.
Axiom proof_of_cost_for_prime_safety_wit_49 : cost_for_prime_safety_wit_49.
Axiom proof_of_cost_for_prime_safety_wit_50 : cost_for_prime_safety_wit_50.
Axiom proof_of_cost_for_prime_safety_wit_51 : cost_for_prime_safety_wit_51.
Axiom proof_of_cost_for_prime_safety_wit_52 : cost_for_prime_safety_wit_52.
Axiom proof_of_cost_for_prime_safety_wit_53 : cost_for_prime_safety_wit_53.
Axiom proof_of_cost_for_prime_safety_wit_54 : cost_for_prime_safety_wit_54.
Axiom proof_of_cost_for_prime_safety_wit_55 : cost_for_prime_safety_wit_55.
Axiom proof_of_cost_for_prime_safety_wit_56 : cost_for_prime_safety_wit_56.
Axiom proof_of_cost_for_prime_safety_wit_57 : cost_for_prime_safety_wit_57.
Axiom proof_of_cost_for_prime_safety_wit_58 : cost_for_prime_safety_wit_58.
Axiom proof_of_cost_for_prime_safety_wit_59 : cost_for_prime_safety_wit_59.
Axiom proof_of_cost_for_prime_safety_wit_60 : cost_for_prime_safety_wit_60.
Axiom proof_of_cost_for_prime_safety_wit_61 : cost_for_prime_safety_wit_61.
Axiom proof_of_cost_for_prime_safety_wit_62 : cost_for_prime_safety_wit_62.
Axiom proof_of_cost_for_prime_safety_wit_63 : cost_for_prime_safety_wit_63.
Axiom proof_of_cost_for_prime_safety_wit_64 : cost_for_prime_safety_wit_64.
Axiom proof_of_cost_for_prime_safety_wit_65 : cost_for_prime_safety_wit_65.
Axiom proof_of_cost_for_prime_safety_wit_66 : cost_for_prime_safety_wit_66.
Axiom proof_of_cost_for_prime_safety_wit_67 : cost_for_prime_safety_wit_67.
Axiom proof_of_cost_for_prime_safety_wit_68 : cost_for_prime_safety_wit_68.
Axiom proof_of_cost_for_prime_safety_wit_69 : cost_for_prime_safety_wit_69.
Axiom proof_of_cost_for_prime_safety_wit_70 : cost_for_prime_safety_wit_70.
Axiom proof_of_cost_for_prime_safety_wit_71 : cost_for_prime_safety_wit_71.
Axiom proof_of_cost_for_prime_safety_wit_72 : cost_for_prime_safety_wit_72.
Axiom proof_of_cost_for_prime_safety_wit_73 : cost_for_prime_safety_wit_73.
Axiom proof_of_cost_for_prime_safety_wit_74 : cost_for_prime_safety_wit_74.
Axiom proof_of_cost_for_prime_safety_wit_75 : cost_for_prime_safety_wit_75.
Axiom proof_of_cost_for_prime_safety_wit_76 : cost_for_prime_safety_wit_76.
Axiom proof_of_cost_for_prime_safety_wit_77 : cost_for_prime_safety_wit_77.
Axiom proof_of_cost_for_prime_safety_wit_78 : cost_for_prime_safety_wit_78.
Axiom proof_of_cost_for_prime_safety_wit_79 : cost_for_prime_safety_wit_79.
Axiom proof_of_cost_for_prime_safety_wit_80 : cost_for_prime_safety_wit_80.
Axiom proof_of_cost_for_prime_safety_wit_81 : cost_for_prime_safety_wit_81.
Axiom proof_of_cost_for_prime_safety_wit_82 : cost_for_prime_safety_wit_82.
Axiom proof_of_cost_for_prime_safety_wit_83 : cost_for_prime_safety_wit_83.
Axiom proof_of_cost_for_prime_safety_wit_84 : cost_for_prime_safety_wit_84.
Axiom proof_of_cost_for_prime_safety_wit_85 : cost_for_prime_safety_wit_85.
Axiom proof_of_cost_for_prime_safety_wit_86 : cost_for_prime_safety_wit_86.
Axiom proof_of_cost_for_prime_safety_wit_87 : cost_for_prime_safety_wit_87.
Axiom proof_of_cost_for_prime_safety_wit_88 : cost_for_prime_safety_wit_88.
Axiom proof_of_cost_for_prime_entail_wit_1 : cost_for_prime_entail_wit_1.
Axiom proof_of_cost_for_prime_entail_wit_2_1 : cost_for_prime_entail_wit_2_1.
Axiom proof_of_cost_for_prime_entail_wit_2_2 : cost_for_prime_entail_wit_2_2.
Axiom proof_of_cost_for_prime_entail_wit_2_3 : cost_for_prime_entail_wit_2_3.
Axiom proof_of_cost_for_prime_entail_wit_2_4 : cost_for_prime_entail_wit_2_4.
Axiom proof_of_cost_for_prime_entail_wit_3_1 : cost_for_prime_entail_wit_3_1.
Axiom proof_of_cost_for_prime_entail_wit_3_2 : cost_for_prime_entail_wit_3_2.
Axiom proof_of_cost_for_prime_entail_wit_3_3 : cost_for_prime_entail_wit_3_3.
Axiom proof_of_cost_for_prime_entail_wit_4_1 : cost_for_prime_entail_wit_4_1.
Axiom proof_of_cost_for_prime_entail_wit_4_2 : cost_for_prime_entail_wit_4_2.
Axiom proof_of_cost_for_prime_entail_wit_5_1 : cost_for_prime_entail_wit_5_1.
Axiom proof_of_cost_for_prime_entail_wit_5_2 : cost_for_prime_entail_wit_5_2.
Axiom proof_of_cost_for_prime_entail_wit_5_3 : cost_for_prime_entail_wit_5_3.
Axiom proof_of_cost_for_prime_entail_wit_5_4 : cost_for_prime_entail_wit_5_4.
Axiom proof_of_cost_for_prime_entail_wit_5_5 : cost_for_prime_entail_wit_5_5.
Axiom proof_of_cost_for_prime_entail_wit_5_6 : cost_for_prime_entail_wit_5_6.
Axiom proof_of_cost_for_prime_entail_wit_5_7 : cost_for_prime_entail_wit_5_7.
Axiom proof_of_cost_for_prime_entail_wit_5_8 : cost_for_prime_entail_wit_5_8.
Axiom proof_of_cost_for_prime_entail_wit_5_9 : cost_for_prime_entail_wit_5_9.
Axiom proof_of_cost_for_prime_entail_wit_6_1 : cost_for_prime_entail_wit_6_1.
Axiom proof_of_cost_for_prime_entail_wit_6_2 : cost_for_prime_entail_wit_6_2.
Axiom proof_of_cost_for_prime_entail_wit_7_1 : cost_for_prime_entail_wit_7_1.
Axiom proof_of_cost_for_prime_entail_wit_7_2 : cost_for_prime_entail_wit_7_2.
Axiom proof_of_cost_for_prime_entail_wit_7_3 : cost_for_prime_entail_wit_7_3.
Axiom proof_of_cost_for_prime_entail_wit_7_4 : cost_for_prime_entail_wit_7_4.
Axiom proof_of_cost_for_prime_entail_wit_7_5 : cost_for_prime_entail_wit_7_5.
Axiom proof_of_cost_for_prime_entail_wit_7_6 : cost_for_prime_entail_wit_7_6.
Axiom proof_of_cost_for_prime_entail_wit_7_7 : cost_for_prime_entail_wit_7_7.
Axiom proof_of_cost_for_prime_entail_wit_8 : cost_for_prime_entail_wit_8.
Axiom proof_of_cost_for_prime_entail_wit_9_1 : cost_for_prime_entail_wit_9_1.
Axiom proof_of_cost_for_prime_entail_wit_9_2 : cost_for_prime_entail_wit_9_2.
Axiom proof_of_cost_for_prime_entail_wit_9_3 : cost_for_prime_entail_wit_9_3.
Axiom proof_of_cost_for_prime_entail_wit_9_4 : cost_for_prime_entail_wit_9_4.
Axiom proof_of_cost_for_prime_return_wit_1 : cost_for_prime_return_wit_1.
Axiom proof_of_cost_for_prime_return_wit_2 : cost_for_prime_return_wit_2.
Axiom proof_of_cost_for_prime_partial_solve_wit_1 : cost_for_prime_partial_solve_wit_1.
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
Axiom proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Axiom proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Axiom proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Axiom proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4_pure : solver_partial_solve_wit_4_pure.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1.

End VC_Correct.
