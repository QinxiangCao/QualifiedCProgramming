From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P005_707A_brains_photos_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (photo: (@list (@list Z))),
HoareFun ([ * i8; i32; i32], i32)%ctype
  (fun '((_ as px), ((_ as n), (_ as m))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (n = ((@Zlength (@list Z)) (photo))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Zlength Z) ((Znth i photo inhabitant))) = m)) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> forall (j : Z), (((0 <= j) /\ (j < m)) -> (((((((Znth j (Znth i photo inhabitant) 0) = 67) \/ ((Znth j (Znth i photo inhabitant) 0) = 77)) \/ ((Znth j (Znth i photo inhabitant) 0) = 89)) \/ ((Znth j (Znth i photo inhabitant) 0) = 87)) \/ ((Znth j (Znth i photo inhabitant) 0) = 71)) \/ ((Znth j (Znth i photo inhabitant) 0) = 66)))) ”
  &&  (CharArray.full px (n * m ) ((@concat Z) (photo)) )))
  (fun '((_ as px), ((_ as n), (_ as m))) retval =>
  (EX (out: bool) ,
  “ (Spec photo out ) ”
  &&  “ (SolverReturnBridge out retval ) ”
  &&  (CharArray.full px (n * m ) ((@concat Z) (photo)) )))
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
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (n = ((@Zlength (@list Z)) (photo)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Zlength Z) ((Znth i photo inhabitant))) = m))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> forall (j : Z), (((0 <= j) /\ (j < m)) -> (((((((Znth j (Znth i photo inhabitant) 0) = 67) \/ ((Znth j (Znth i photo inhabitant) 0) = 77)) \/ ((Znth j (Znth i photo inhabitant) 0) = 89)) \/ ((Znth j (Znth i photo inhabitant) 0) = 87)) \/ ((Znth j (Znth i photo inhabitant) 0) = 71)) \/ ((Znth j (Znth i photo inhabitant) 0) = 66))))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (n = ((@Zlength (@list Z)) (photo)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH8 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
|--
  “ ((n * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n * m )) ”
.

Definition solver_safety_wit_3 :=
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < (n * m ))) (PreH2 : (n = ((@Zlength (@list Z)) (photo)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH9 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH10 : (0 <= i)) (PreH11 : (i <= (n * m ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (67 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 67) ”
.

Definition solver_safety_wit_4 :=
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) <> 67)) (PreH2 : (i < (n * m ))) (PreH3 : (n = ((@Zlength (@list Z)) (photo)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH10 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH11 : (0 <= i)) (PreH12 : (i <= (n * m ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (77 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 77) ”
.

Definition solver_safety_wit_5 :=
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) <> 77)) (PreH2 : ((Znth i ((@concat Z) (photo)) 0) <> 67)) (PreH3 : (i < (n * m ))) (PreH4 : (n = ((@Zlength (@list Z)) (photo)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH11 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH12 : (0 <= i)) (PreH13 : (i <= (n * m ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (89 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 89) ”
.

Definition solver_safety_wit_6 :=
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) = 77)) (PreH2 : ((Znth i ((@concat Z) (photo)) 0) <> 67)) (PreH3 : (i < (n * m ))) (PreH4 : (n = ((@Zlength (@list Z)) (photo)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH11 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH12 : (0 <= i)) (PreH13 : (i <= (n * m ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) = 67)) (PreH2 : (i < (n * m ))) (PreH3 : (n = ((@Zlength (@list Z)) (photo)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH10 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH11 : (0 <= i)) (PreH12 : (i <= (n * m ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) = 89)) (PreH2 : ((Znth i ((@concat Z) (photo)) 0) <> 77)) (PreH3 : ((Znth i ((@concat Z) (photo)) 0) <> 67)) (PreH4 : (i < (n * m ))) (PreH5 : (n = ((@Zlength (@list Z)) (photo)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH12 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH13 : (0 <= i)) (PreH14 : (i <= (n * m ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= (n * m ))) (PreH2 : (n = ((@Zlength (@list Z)) (photo)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH9 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH10 : (0 <= i)) (PreH11 : (i <= (n * m ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) <> 89)) (PreH2 : ((Znth i ((@concat Z) (photo)) 0) <> 77)) (PreH3 : ((Znth i ((@concat Z) (photo)) 0) <> 67)) (PreH4 : (i < (n * m ))) (PreH5 : (n = ((@Zlength (@list Z)) (photo)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH12 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH13 : (0 <= i)) (PreH14 : (i <= (n * m ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) <> 89)) (PreH2 : ((Znth i ((@concat Z) (photo)) 0) <> 77)) (PreH3 : ((Znth i ((@concat Z) (photo)) 0) <> 67)) (PreH4 : (i < (n * m ))) (PreH5 : (n = ((@Zlength (@list Z)) (photo)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH12 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH13 : (0 <= i)) (PreH14 : (i <= (n * m ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (n = ((@Zlength (@list Z)) (photo)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Zlength Z) ((Znth i photo inhabitant))) = m))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> forall (j : Z), (((0 <= j) /\ (j < m)) -> (((((((Znth j (Znth i photo inhabitant) 0) = 67) \/ ((Znth j (Znth i photo inhabitant) 0) = 77)) \/ ((Znth j (Znth i photo inhabitant) 0) = 89)) \/ ((Znth j (Znth i photo inhabitant) 0) = 87)) \/ ((Znth j (Znth i photo inhabitant) 0) = 71)) \/ ((Znth j (Znth i photo inhabitant) 0) = 66))))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
|--
  “ (n = ((@Zlength (@list Z)) (photo))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m)) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66)))) ”
  &&  “ (((@Zlength Z) (((@concat Z) (photo)))) = (n * m )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89))) ”
  &&  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
) \/
(
forall (photo: (@list (@list Z))) (n: Z) (m: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (n = ((@Zlength (@list Z)) (photo)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Zlength Z) ((Znth i photo inhabitant))) = m))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> forall (j : Z), (((0 <= j) /\ (j < m)) -> (((((((Znth j (Znth i photo inhabitant) 0) = 67) \/ ((Znth j (Znth i photo inhabitant) 0) = 77)) \/ ((Znth j (Znth i photo inhabitant) 0) = 89)) \/ ((Znth j (Znth i photo inhabitant) 0) = 87)) \/ ((Znth j (Znth i photo inhabitant) 0) = 71)) \/ ((Znth j (Znth i photo inhabitant) 0) = 66))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89))) ”
  &&  “ (((@Zlength Z) (((@concat Z) (photo)))) = (n * m )) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (photo: (@list (@list Z))) (n: Z) (m: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (n = ((@Zlength (@list Z)) (photo)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Zlength Z) ((Znth i photo inhabitant))) = m))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> forall (j : Z), (((0 <= j) /\ (j < m)) -> (((((((Znth j (Znth i photo inhabitant) 0) = 67) \/ ((Znth j (Znth i photo inhabitant) 0) = 77)) \/ ((Znth j (Znth i photo inhabitant) 0) = 89)) \/ ((Znth j (Znth i photo inhabitant) 0) = 87)) \/ ((Znth j (Znth i photo inhabitant) 0) = 71)) \/ ((Znth j (Znth i photo inhabitant) 0) = 66))))),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (photo: (@list (@list Z))) (n: Z) (m: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (n = ((@Zlength (@list Z)) (photo)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Zlength Z) ((Znth i photo inhabitant))) = m))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> forall (j : Z), (((0 <= j) /\ (j < m)) -> (((((((Znth j (Znth i photo inhabitant) 0) = 67) \/ ((Znth j (Znth i photo inhabitant) 0) = 77)) \/ ((Znth j (Znth i photo inhabitant) 0) = 89)) \/ ((Znth j (Znth i photo inhabitant) 0) = 87)) \/ ((Znth j (Znth i photo inhabitant) 0) = 71)) \/ ((Znth j (Znth i photo inhabitant) 0) = 66))))),
  (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))
.

Definition solver_entail_wit_2 :=
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) <> 89)) (PreH2 : ((Znth i ((@concat Z) (photo)) 0) <> 77)) (PreH3 : ((Znth i ((@concat Z) (photo)) 0) <> 67)) (PreH4 : (i < (n * m ))) (PreH5 : (n = ((@Zlength (@list Z)) (photo)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH12 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH13 : (0 <= i)) (PreH14 : (i <= (n * m ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
|--
  “ (n = ((@Zlength (@list Z)) (photo))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m)) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66)))) ”
  &&  “ (((@Zlength Z) (((@concat Z) (photo)))) = (n * m )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89))) ”
  &&  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
.

Definition solver_return_wit_1 :=
(
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= (n * m ))) (PreH2 : (n = ((@Zlength (@list Z)) (photo)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH9 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH10 : (0 <= i)) (PreH11 : (i <= (n * m ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
|--
  EX (out: bool) ,
  “ (Spec photo out ) ”
  &&  “ (SolverReturnBridge out 0 ) ”
  &&  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
) \/
(
forall (photo: (@list (@list Z))) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= (n * m ))) (PreH2 : (n = ((@Zlength (@list Z)) (photo)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH9 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH10 : (0 <= i)) (PreH11 : (i <= (n * m ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  TT && emp 
|--
  EX (out: bool) ,
  “ (Spec photo out ) ”
  &&  “ (SolverReturnBridge out 0 ) ”
  &&  emp
).

Definition solver_return_wit_2 :=
(
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) = 77)) (PreH2 : ((Znth i ((@concat Z) (photo)) 0) <> 67)) (PreH3 : (i < (n * m ))) (PreH4 : (n = ((@Zlength (@list Z)) (photo)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH11 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH12 : (0 <= i)) (PreH13 : (i <= (n * m ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
|--
  EX (out: bool) ,
  “ (Spec photo out ) ”
  &&  “ (SolverReturnBridge out 1 ) ”
  &&  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
) \/
(
forall (photo: (@list (@list Z))) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) = 77)) (PreH2 : ((Znth i ((@concat Z) (photo)) 0) <> 67)) (PreH3 : (i < (n * m ))) (PreH4 : (n = ((@Zlength (@list Z)) (photo)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH11 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH12 : (0 <= i)) (PreH13 : (i <= (n * m ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  TT && emp 
|--
  EX (out: bool) ,
  “ (Spec photo out ) ”
  &&  “ (SolverReturnBridge out 1 ) ”
  &&  emp
).

Definition solver_return_wit_3 :=
(
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) = 67)) (PreH2 : (i < (n * m ))) (PreH3 : (n = ((@Zlength (@list Z)) (photo)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH10 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH11 : (0 <= i)) (PreH12 : (i <= (n * m ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
|--
  EX (out: bool) ,
  “ (Spec photo out ) ”
  &&  “ (SolverReturnBridge out 1 ) ”
  &&  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
) \/
(
forall (photo: (@list (@list Z))) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) = 67)) (PreH2 : (i < (n * m ))) (PreH3 : (n = ((@Zlength (@list Z)) (photo)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH10 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH11 : (0 <= i)) (PreH12 : (i <= (n * m ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  TT && emp 
|--
  EX (out: bool) ,
  “ (Spec photo out ) ”
  &&  “ (SolverReturnBridge out 1 ) ”
  &&  emp
).

Definition solver_return_wit_4 :=
(
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) = 89)) (PreH2 : ((Znth i ((@concat Z) (photo)) 0) <> 77)) (PreH3 : ((Znth i ((@concat Z) (photo)) 0) <> 67)) (PreH4 : (i < (n * m ))) (PreH5 : (n = ((@Zlength (@list Z)) (photo)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH12 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH13 : (0 <= i)) (PreH14 : (i <= (n * m ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
|--
  EX (out: bool) ,
  “ (Spec photo out ) ”
  &&  “ (SolverReturnBridge out 1 ) ”
  &&  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
) \/
(
forall (photo: (@list (@list Z))) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) = 89)) (PreH2 : ((Znth i ((@concat Z) (photo)) 0) <> 77)) (PreH3 : ((Znth i ((@concat Z) (photo)) 0) <> 67)) (PreH4 : (i < (n * m ))) (PreH5 : (n = ((@Zlength (@list Z)) (photo)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH12 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH13 : (0 <= i)) (PreH14 : (i <= (n * m ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  TT && emp 
|--
  EX (out: bool) ,
  “ (Spec photo out ) ”
  &&  “ (SolverReturnBridge out 1 ) ”
  &&  emp
).

Definition solver_partial_solve_wit_1 :=
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < (n * m ))) (PreH2 : (n = ((@Zlength (@list Z)) (photo)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH9 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH10 : (0 <= i)) (PreH11 : (i <= (n * m ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
|--
  “ (i < (n * m )) ”
  &&  “ (n = ((@Zlength (@list Z)) (photo))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m)) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66)))) ”
  &&  “ (((@Zlength Z) (((@concat Z) (photo)))) = (n * m )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89))) ”
  &&  (((px + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@concat Z) (photo)) 0))
  **  (CharArray.missing_i px i 0 (n * m ) ((@concat Z) (photo)) )
.

Definition solver_partial_solve_wit_2 :=
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) <> 67)) (PreH2 : (i < (n * m ))) (PreH3 : (n = ((@Zlength (@list Z)) (photo)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH10 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH11 : (0 <= i)) (PreH12 : (i <= (n * m ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
|--
  “ ((Znth i ((@concat Z) (photo)) 0) <> 67) ”
  &&  “ (i < (n * m )) ”
  &&  “ (n = ((@Zlength (@list Z)) (photo))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m)) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66)))) ”
  &&  “ (((@Zlength Z) (((@concat Z) (photo)))) = (n * m )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89))) ”
  &&  (((px + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@concat Z) (photo)) 0))
  **  (CharArray.missing_i px i 0 (n * m ) ((@concat Z) (photo)) )
.

Definition solver_partial_solve_wit_3 :=
forall (photo: (@list (@list Z))) (px: Z) (n: Z) (m: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth i ((@concat Z) (photo)) 0) <> 77)) (PreH2 : ((Znth i ((@concat Z) (photo)) 0) <> 67)) (PreH3 : (i < (n * m ))) (PreH4 : (n = ((@Zlength (@list Z)) (photo)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m))) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66))))) (PreH11 : (((@Zlength Z) (((@concat Z) (photo)))) = (n * m ))) (PreH12 : (0 <= i)) (PreH13 : (i <= (n * m ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89)))),
  (CharArray.full px (n * m ) ((@concat Z) (photo)) )
|--
  “ ((Znth i ((@concat Z) (photo)) 0) <> 77) ”
  &&  “ ((Znth i ((@concat Z) (photo)) 0) <> 67) ”
  &&  “ (i < (n * m )) ”
  &&  “ (n = ((@Zlength (@list Z)) (photo))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> (((@Zlength Z) ((Znth r photo inhabitant))) = m)) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < n)) -> forall (c : Z), (((0 <= c) /\ (c < m)) -> (((((((Znth c (Znth r photo inhabitant) 0) = 67) \/ ((Znth c (Znth r photo inhabitant) 0) = 77)) \/ ((Znth c (Znth r photo inhabitant) 0) = 89)) \/ ((Znth c (Znth r photo inhabitant) 0) = 87)) \/ ((Znth c (Znth r photo inhabitant) 0) = 71)) \/ ((Znth c (Znth r photo inhabitant) 0) = 66)))) ”
  &&  “ (((@Zlength Z) (((@concat Z) (photo)))) = (n * m )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((((Znth k ((@concat Z) (photo)) 0) <> 67) /\ ((Znth k ((@concat Z) (photo)) 0) <> 77)) /\ ((Znth k ((@concat Z) (photo)) 0) <> 89))) ”
  &&  (((px + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@concat Z) (photo)) 0))
  **  (CharArray.missing_i px i 0 (n * m ) ((@concat Z) (photo)) )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_return_wit_4 : solver_return_wit_4.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.

End VC_Correct.
