From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as d), ((_ as h), ((_ as eu), (_ as ev))))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )))
  (fun '((_ as n), ((_ as d), ((_ as h), ((_ as eu), (_ as ev))))) retval =>
(orp
  (“ (retval = (-1)) ”
  &&  “ (Spec n d h (@None (@list (Z * Z))) ) ”
  &&  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) ))
  (EX (edges: (@list (Z * Z)))  (eu_data: (@list Z))  (ev_data: (@list Z)) ,
  “ (Spec n d h ((@Some (@list (Z * Z))) (edges)) ) ”
  &&  “ (retval = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = ((@fst Z Z) ((Znth i edges inhabitant)))) /\ ((Znth i ev_data 0) = ((@snd Z Z) ((Znth i edges inhabitant)))))) ”
  &&  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data ))))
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
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ ((2 * h ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * h )) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (d < h)) (PreH2 : (d <= (2 * h ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ False ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (d >= h)) (PreH2 : (d <= (2 * h ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (d = 1)) (PreH2 : (d >= h)) (PreH3 : (d <= (2 * h ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= h)) (PreH7 : (h <= d)) (PreH8 : (d <= (n - 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (n > 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h ))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (d > (2 * h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (d > (2 * h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (n > 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h ))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1 ))) (PreH6 : (Feasible n d h )),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_11 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1 ))) (PreH6 : (Feasible n d h )),
  ((( &( "next" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_12 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1 ))) (PreH6 : (Feasible n d h )),
  ((( &( "last" ) )) # Int  |->_)
  **  ((( &( "next" ) )) # Int  |-> 2)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1 ))) (PreH6 : (Feasible n d h )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "last" ) )) # Int  |-> 1)
  **  ((( &( "next" ) )) # Int  |-> 2)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_14 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> next)
|--
  “ ((next + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (next + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> next)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> (next + 1 ))
  **  ((( &( "last" ) )) # Int  |-> next)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> (next + 1 ))
  **  ((( &( "last" ) )) # Int  |-> next)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i >= h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_21 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i >= h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> 1)
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_22 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1 ))) (PreH6 : (Feasible n d h )) (PreH7 : (0 <= i)) (PreH8 : (i <= (d - h ))) (PreH9 : (count = (h + i ))) (PreH10 : (next = ((h + i ) + 2 ))) (PreH11 : (i = 0)) (PreH12 : (last = 1)) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ ((d - h ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d - h )) ”
.

Definition solver_safety_wit_23 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1 ))) (PreH6 : (Feasible n d h )) (PreH7 : (0 <= i)) (PreH8 : (i <= (d - h ))) (PreH9 : (count = (h + i ))) (PreH10 : (next = ((h + i ) + 2 ))) (PreH11 : (0 < i)) (PreH12 : (last = ((h + i ) + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ ((d - h ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d - h )) ”
.

Definition solver_safety_wit_24 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (0 < i)) (PreH13 : (last = ((h + i ) + 1 ))) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition solver_safety_wit_25 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (0 < i)) (PreH13 : (last = ((h + i ) + 1 ))) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_26 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (i = 0)) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition solver_safety_wit_27 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (i = 0)) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_28 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (0 < i)) (PreH13 : (last = ((h + i ) + 1 ))) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> next)
|--
  “ ((next + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (next + 1 )) ”
.

Definition solver_safety_wit_29 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (0 < i)) (PreH13 : (last = ((h + i ) + 1 ))) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> next)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_30 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (i = 0)) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> next)
|--
  “ ((next + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (next + 1 )) ”
.

Definition solver_safety_wit_31 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (i = 0)) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> next)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_32 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (0 < i)) (PreH13 : (last = ((h + i ) + 1 ))) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> (next + 1 ))
  **  ((( &( "last" ) )) # Int  |-> next)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_33 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (0 < i)) (PreH13 : (last = ((h + i ) + 1 ))) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> (next + 1 ))
  **  ((( &( "last" ) )) # Int  |-> next)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_34 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (i = 0)) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> (next + 1 ))
  **  ((( &( "last" ) )) # Int  |-> next)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_35 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (i = 0)) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> (next + 1 ))
  **  ((( &( "last" ) )) # Int  |-> next)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_36 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (d = h)) (PreH2 : (i >= (d - h ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1 ))) (PreH8 : (Feasible n d h )) (PreH9 : (0 <= i)) (PreH10 : (i <= (d - h ))) (PreH11 : (count = (h + i ))) (PreH12 : (next = ((h + i ) + 2 ))) (PreH13 : (0 < i)) (PreH14 : (last = ((h + i ) + 1 ))) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  ((( &( "attach" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ False ”
.

Definition solver_safety_wit_37 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (d <> h)) (PreH2 : (i >= (d - h ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1 ))) (PreH8 : (Feasible n d h )) (PreH9 : (0 <= i)) (PreH10 : (i <= (d - h ))) (PreH11 : (count = (h + i ))) (PreH12 : (next = ((h + i ) + 2 ))) (PreH13 : (0 < i)) (PreH14 : (last = ((h + i ) + 1 ))) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  ((( &( "attach" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_38 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (d <> h)) (PreH2 : (i >= (d - h ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1 ))) (PreH8 : (Feasible n d h )) (PreH9 : (0 <= i)) (PreH10 : (i <= (d - h ))) (PreH11 : (count = (h + i ))) (PreH12 : (next = ((h + i ) + 2 ))) (PreH13 : (i = 0)) (PreH14 : (last = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  ((( &( "attach" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ False ”
.

Definition solver_safety_wit_39 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (d = h)) (PreH2 : (i >= (d - h ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1 ))) (PreH8 : (Feasible n d h )) (PreH9 : (0 <= i)) (PreH10 : (i <= (d - h ))) (PreH11 : (count = (h + i ))) (PreH12 : (next = ((h + i ) + 2 ))) (PreH13 : (i = 0)) (PreH14 : (last = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  ((( &( "attach" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_40 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "attach" ) )) # Int  |-> attach)
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ False ”
.

Definition solver_safety_wit_41 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "attach" ) )) # Int  |-> attach)
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ False ”
.

Definition solver_safety_wit_42 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "attach" ) )) # Int  |-> attach)
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ False ”
.

Definition solver_safety_wit_43 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "attach" ) )) # Int  |-> attach)
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ False ”
.

Definition solver_safety_wit_44 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "attach" ) )) # Int  |-> attach)
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition solver_safety_wit_45 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "attach" ) )) # Int  |-> attach)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_46 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "attach" ) )) # Int  |-> attach)
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition solver_safety_wit_47 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "attach" ) )) # Int  |-> attach)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_48 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "attach" ) )) # Int  |-> attach)
|--
  “ ((next + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (next + 1 )) ”
.

Definition solver_safety_wit_49 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "attach" ) )) # Int  |-> attach)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_50 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "attach" ) )) # Int  |-> attach)
|--
  “ ((next + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (next + 1 )) ”
.

Definition solver_safety_wit_51 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "eu" ) )) # Ptr  |-> eu)
  **  ((( &( "ev" ) )) # Ptr  |-> ev)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((( &( "next" ) )) # Int  |-> next)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "attach" ) )) # Int  |-> attach)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1_1 :=
(
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (n <= 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h ))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1 ))),
  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
) \/
(
forall (n: Z) (d: Z) (h: Z)  (PreH1 : (n <= 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h ))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1 ))),
  TT && emp 
|--
  “ (Feasible n 1 h ) ”
  &&  emp
).

Definition solver_entail_wit_1_1_split_goal_1 :=
forall (n: Z) (d: Z) (h: Z)  (PreH1 : (n <= 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h ))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1 ))),
  (Feasible n 1 h )
.

Definition solver_entail_wit_1_2 :=
(
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (d <> 1)) (PreH2 : (d >= h)) (PreH3 : (d <= (2 * h ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= h)) (PreH7 : (h <= d)) (PreH8 : (d <= (n - 1 ))),
  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
) \/
(
forall (n: Z) (d: Z) (h: Z)  (PreH1 : (d <> 1)) (PreH2 : (d >= h)) (PreH3 : (d <= (2 * h ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= h)) (PreH7 : (h <= d)) (PreH8 : (d <= (n - 1 ))),
  TT && emp 
|--
  “ (Feasible n d h ) ”
  &&  emp
).

Definition solver_entail_wit_1_2_split_goal_1 :=
forall (n: Z) (d: Z) (h: Z)  (PreH1 : (d <> 1)) (PreH2 : (d >= h)) (PreH3 : (d <= (2 * h ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= h)) (PreH7 : (h <= d)) (PreH8 : (d <= (n - 1 ))),
  (Feasible n d h )
.

Definition solver_entail_wit_2 :=
(
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1 ))) (PreH6 : (Feasible n d h )),
  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  EX (eu_data: (@list Z))  (ev_data: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= h) ”
  &&  “ (0 = 0) ”
  &&  “ (2 = (0 + 2 )) ”
  &&  “ (1 = (0 + 1 )) ”
  &&  “ (((@Zlength Z) (eu_data)) = 0) ”
  &&  “ (((@Zlength Z) (ev_data)) = 0) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) )) ”
  &&  (IntArray.seg eu 0 0 eu_data )
  **  (IntArray.undef_seg eu 0 (n - 1 ) )
  **  (IntArray.seg ev 0 0 ev_data )
  **  (IntArray.undef_seg ev 0 (n - 1 ) )
) \/
(
forall (n: Z) (d: Z) (h: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1 ))) (PreH6 : (Feasible n d h )),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (CanonicalEndpoints d h k (Znth k (@nil Z) 0) (Znth k (@nil Z) 0) )) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (n: Z) (d: Z) (h: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1 ))) (PreH6 : (Feasible n d h )),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (CanonicalEndpoints d h k (Znth k (@nil Z) 0) (Znth k (@nil Z) 0) ))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (n: Z) (d: Z) (h: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1 ))) (PreH6 : (Feasible n d h )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_2_split_goal_3 :=
forall (n: Z) (d: Z) (h: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1 ))) (PreH6 : (Feasible n d h )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_3 :=
(
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
|--
  EX (eu_data_2: (@list Z))  (ev_data_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= h) ”
  &&  “ ((count + 1 ) = (i + 1 )) ”
  &&  “ ((next + 1 ) = ((i + 1 ) + 2 )) ”
  &&  “ (next = ((i + 1 ) + 1 )) ”
  &&  “ (((@Zlength Z) (eu_data_2)) = (count + 1 )) ”
  &&  “ (((@Zlength Z) (ev_data_2)) = (count + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 0) (Znth k ev_data_2 0) )) ”
  &&  (IntArray.seg eu 0 (count + 1 ) eu_data_2 )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 (count + 1 ) ev_data_2 )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
) \/
(
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) 0) (Znth k ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) 0) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (ev_data) (((@cons Z) ((i + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (eu_data) (((@cons Z) ((i + 1 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) 0) (Znth k ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) 0) ))
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (((@Zlength Z) (((@app Z) (ev_data) (((@cons Z) ((i + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (((@Zlength Z) (((@app Z) (eu_data) (((@cons Z) ((i + 1 )) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_entail_wit_4 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i >= h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  EX (eu_data_2: (@list Z))  (ev_data_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (d - h )) ”
  &&  “ (count = (h + 0 )) ”
  &&  “ (next = ((h + 0 ) + 2 )) ”
  &&  “ (0 = 0) ”
  &&  “ (1 = 1) ”
  &&  “ (((@Zlength Z) (eu_data_2)) = count) ”
  &&  “ (((@Zlength Z) (ev_data_2)) = count) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data_2 0) (Znth k ev_data_2 0) )) ”
  &&  (IntArray.seg eu 0 count eu_data_2 )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data_2 )
  **  (IntArray.undef_seg ev count (n - 1 ) )
.

Definition solver_entail_wit_5_1 :=
(
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (0 < i)) (PreH13 : (last = ((h + i ) + 1 ))) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
|--
  EX (eu_data_2: (@list Z))  (ev_data_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (d - h )) ”
  &&  “ ((count + 1 ) = (h + (i + 1 ) )) ”
  &&  “ ((next + 1 ) = ((h + (i + 1 ) ) + 2 )) ”
  &&  “ (0 < (i + 1 )) ”
  &&  “ (next = ((h + (i + 1 ) ) + 1 )) ”
  &&  “ (((@Zlength Z) (eu_data_2)) = (count + 1 )) ”
  &&  “ (((@Zlength Z) (ev_data_2)) = (count + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 0) (Znth k ev_data_2 0) )) ”
  &&  (IntArray.seg eu 0 (count + 1 ) eu_data_2 )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 (count + 1 ) ev_data_2 )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
) \/
(
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (0 < i)) (PreH13 : (last = ((h + i ) + 1 ))) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) 0) (Znth k ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) 0) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (ev_data) (((@cons Z) (((h + i ) + 2 )) ((@nil Z))))))) = ((h + i ) + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (eu_data) (((@cons Z) (((h + i ) + 1 )) ((@nil Z))))))) = ((h + i ) + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_5_1_split_goal_1 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (0 < i)) (PreH13 : (last = ((h + i ) + 1 ))) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) 0) (Znth k ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) 0) ))
.

Definition solver_entail_wit_5_1_split_goal_2 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (0 < i)) (PreH13 : (last = ((h + i ) + 1 ))) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (((@Zlength Z) (((@app Z) (ev_data) (((@cons Z) (((h + i ) + 2 )) ((@nil Z))))))) = ((h + i ) + 1 ))
.

Definition solver_entail_wit_5_1_split_goal_3 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (0 < i)) (PreH13 : (last = ((h + i ) + 1 ))) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (((@Zlength Z) (((@app Z) (eu_data) (((@cons Z) (((h + i ) + 1 )) ((@nil Z))))))) = ((h + i ) + 1 ))
.

Definition solver_entail_wit_5_2 :=
(
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (i = 0)) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
|--
  EX (eu_data_2: (@list Z))  (ev_data_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (d - h )) ”
  &&  “ ((count + 1 ) = (h + (i + 1 ) )) ”
  &&  “ ((next + 1 ) = ((h + (i + 1 ) ) + 2 )) ”
  &&  “ (0 < (i + 1 )) ”
  &&  “ (next = ((h + (i + 1 ) ) + 1 )) ”
  &&  “ (((@Zlength Z) (eu_data_2)) = (count + 1 )) ”
  &&  “ (((@Zlength Z) (ev_data_2)) = (count + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 0) (Znth k ev_data_2 0) )) ”
  &&  (IntArray.seg eu 0 (count + 1 ) eu_data_2 )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 (count + 1 ) ev_data_2 )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
) \/
(
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (i = 0)) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) 0) (Znth k ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) 0) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (ev_data) (((@cons Z) (((h + 0 ) + 2 )) ((@nil Z))))))) = ((h + 0 ) + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (eu_data) (((@cons Z) (1) ((@nil Z))))))) = ((h + 0 ) + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_5_2_split_goal_1 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (i = 0)) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) 0) (Znth k ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) 0) ))
.

Definition solver_entail_wit_5_2_split_goal_2 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (i = 0)) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (((@Zlength Z) (((@app Z) (ev_data) (((@cons Z) (((h + 0 ) + 2 )) ((@nil Z))))))) = ((h + 0 ) + 1 ))
.

Definition solver_entail_wit_5_2_split_goal_3 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (i = 0)) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (((@Zlength Z) (((@app Z) (eu_data) (((@cons Z) (1) ((@nil Z))))))) = ((h + 0 ) + 1 ))
.

Definition solver_entail_wit_6_1 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (d <> h)) (PreH2 : (i >= (d - h ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1 ))) (PreH8 : (Feasible n d h )) (PreH9 : (0 <= i)) (PreH10 : (i <= (d - h ))) (PreH11 : (count = (h + i ))) (PreH12 : (next = ((h + i ) + 2 ))) (PreH13 : (0 < i)) (PreH14 : (last = ((h + i ) + 1 ))) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  EX (eu_data_2: (@list Z))  (ev_data_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (d <= count) ”
  &&  “ (count <= (n - 1 )) ”
  &&  “ (next = (count + 2 )) ”
  &&  “ (d <> h) ”
  &&  “ (last = (d + 1 )) ”
  &&  “ (d <> h) ”
  &&  “ (1 = 1) ”
  &&  “ (((@Zlength Z) (eu_data_2)) = count) ”
  &&  “ (((@Zlength Z) (ev_data_2)) = count) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data_2 0) (Znth k ev_data_2 0) )) ”
  &&  (IntArray.seg eu 0 count eu_data_2 )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data_2 )
  **  (IntArray.undef_seg ev count (n - 1 ) )
.

Definition solver_entail_wit_6_2 :=
(
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (d = h)) (PreH2 : (i >= (d - h ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1 ))) (PreH8 : (Feasible n d h )) (PreH9 : (0 <= i)) (PreH10 : (i <= (d - h ))) (PreH11 : (count = (h + i ))) (PreH12 : (next = ((h + i ) + 2 ))) (PreH13 : (i = 0)) (PreH14 : (last = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  EX (eu_data_2: (@list Z))  (ev_data_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (d <= count) ”
  &&  “ (count <= (n - 1 )) ”
  &&  “ (next = (count + 2 )) ”
  &&  “ (d = h) ”
  &&  “ (last = 1) ”
  &&  “ (d = h) ”
  &&  “ (2 = 2) ”
  &&  “ (((@Zlength Z) (eu_data_2)) = count) ”
  &&  “ (((@Zlength Z) (ev_data_2)) = count) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data_2 0) (Znth k ev_data_2 0) )) ”
  &&  (IntArray.seg eu 0 count eu_data_2 )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data_2 )
  **  (IntArray.undef_seg ev count (n - 1 ) )
) \/
(
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (d = h)) (PreH2 : (i >= (d - h ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1 ))) (PreH8 : (Feasible n d h )) (PreH9 : (0 <= i)) (PreH10 : (i <= (d - h ))) (PreH11 : (count = (h + i ))) (PreH12 : (next = ((h + i ) + 2 ))) (PreH13 : (i = 0)) (PreH14 : (last = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) )) ”
  &&  emp
).

Definition solver_entail_wit_6_2_split_goal_1 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (d = h)) (PreH2 : (i >= (d - h ))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1 ))) (PreH8 : (Feasible n d h )) (PreH9 : (0 <= i)) (PreH10 : (i <= (d - h ))) (PreH11 : (count = (h + i ))) (PreH12 : (next = ((h + i ) + 2 ))) (PreH13 : (i = 0)) (PreH14 : (last = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))
.

Definition solver_entail_wit_7_1 :=
(
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
|--
  EX (eu_data_2: (@list Z))  (ev_data_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (d <= (count + 1 )) ”
  &&  “ ((count + 1 ) <= (n - 1 )) ”
  &&  “ ((next + 1 ) = ((count + 1 ) + 2 )) ”
  &&  “ (d = h) ”
  &&  “ (last = 1) ”
  &&  “ (d = h) ”
  &&  “ (attach = 2) ”
  &&  “ (((@Zlength Z) (eu_data_2)) = (count + 1 )) ”
  &&  “ (((@Zlength Z) (ev_data_2)) = (count + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 0) (Znth k ev_data_2 0) )) ”
  &&  (IntArray.seg eu 0 (count + 1 ) eu_data_2 )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 (count + 1 ) ev_data_2 )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
) \/
(
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) 0) (Znth k ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) 0) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (ev_data) (((@cons Z) ((count + 2 )) ((@nil Z))))))) = (count + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (eu_data) (((@cons Z) (2) ((@nil Z))))))) = (count + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_7_1_split_goal_1 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) 0) (Znth k ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) 0) ))
.

Definition solver_entail_wit_7_1_split_goal_2 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (((@Zlength Z) (((@app Z) (ev_data) (((@cons Z) ((count + 2 )) ((@nil Z))))))) = (count + 1 ))
.

Definition solver_entail_wit_7_1_split_goal_3 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (((@Zlength Z) (((@app Z) (eu_data) (((@cons Z) (2) ((@nil Z))))))) = (count + 1 ))
.

Definition solver_entail_wit_7_2 :=
(
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg ev 0 (count + 1 ) ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
|--
  EX (eu_data_2: (@list Z))  (ev_data_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (d <= (count + 1 )) ”
  &&  “ ((count + 1 ) <= (n - 1 )) ”
  &&  “ ((next + 1 ) = ((count + 1 ) + 2 )) ”
  &&  “ (d <> h) ”
  &&  “ (last = (d + 1 )) ”
  &&  “ (d <> h) ”
  &&  “ (attach = 1) ”
  &&  “ (((@Zlength Z) (eu_data_2)) = (count + 1 )) ”
  &&  “ (((@Zlength Z) (ev_data_2)) = (count + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 0) (Znth k ev_data_2 0) )) ”
  &&  (IntArray.seg eu 0 (count + 1 ) eu_data_2 )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 (count + 1 ) ev_data_2 )
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
) \/
(
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) 0) (Znth k ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) 0) )) ”
  &&  “ (((@Zlength Z) (((@app Z) (ev_data) (((@cons Z) ((count + 2 )) ((@nil Z))))))) = (count + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (eu_data) (((@cons Z) (1) ((@nil Z))))))) = (count + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_7_2_split_goal_1 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  forall (k : Z), (((0 <= k) /\ (k < (count + 1 ))) -> (CanonicalEndpoints d h k (Znth k ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) 0) (Znth k ((@app Z) (ev_data) (((@cons Z) (next) ((@nil Z))))) 0) ))
.

Definition solver_entail_wit_7_2_split_goal_2 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (((@Zlength Z) (((@app Z) (ev_data) (((@cons Z) ((count + 2 )) ((@nil Z))))))) = (count + 1 ))
.

Definition solver_entail_wit_7_2_split_goal_3 :=
forall (n: Z) (d: Z) (h: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (((@Zlength Z) (((@app Z) (eu_data) (((@cons Z) (1) ((@nil Z))))))) = (count + 1 ))
.

Definition solver_return_wit_1 :=
(
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  `(Inhabited (Z * Z)) (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  EX (edges: (@list (Z * Z)))  (eu_data_2: (@list Z))  (ev_data_2: (@list Z)) ,
  “ (Spec n d h ((@Some (@list (Z * Z))) (edges)) ) ”
  &&  “ (count = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data_2 0) = ((@fst Z Z) ((Znth i edges inhabitant)))) /\ ((Znth i ev_data_2 0) = ((@snd Z Z) ((Znth i edges inhabitant)))))) ”
  &&  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data_2 )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data_2 )
) \/
(
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  `(Inhabited (Z * Z)) (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.seg ev 0 count ev_data )
|--
  EX (edges: (@list (Z * Z)))  (eu_data_2: (@list Z))  (ev_data_2: (@list Z)) ,
  “ (Spec n d h ((@Some (@list (Z * Z))) (edges)) ) ”
  &&  “ (count = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data_2 0) = ((@fst Z Z) ((Znth i edges inhabitant)))) /\ ((Znth i ev_data_2 0) = ((@snd Z Z) ((Znth i edges inhabitant)))))) ”
  &&  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data_2 )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data_2 )
).

Definition solver_return_wit_2 :=
(
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  `(Inhabited (Z * Z)) (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  EX (edges: (@list (Z * Z)))  (eu_data_2: (@list Z))  (ev_data_2: (@list Z)) ,
  “ (Spec n d h ((@Some (@list (Z * Z))) (edges)) ) ”
  &&  “ (count = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data_2 0) = ((@fst Z Z) ((Znth i edges inhabitant)))) /\ ((Znth i ev_data_2 0) = ((@snd Z Z) ((Znth i edges inhabitant)))))) ”
  &&  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data_2 )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data_2 )
) \/
(
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  `(Inhabited (Z * Z)) (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.seg ev 0 count ev_data )
|--
  EX (edges: (@list (Z * Z)))  (eu_data_2: (@list Z))  (ev_data_2: (@list Z)) ,
  “ (Spec n d h ((@Some (@list (Z * Z))) (edges)) ) ”
  &&  “ (count = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data_2 0) = ((@fst Z Z) ((Znth i edges inhabitant)))) /\ ((Znth i ev_data_2 0) = ((@snd Z Z) ((Znth i edges inhabitant)))))) ”
  &&  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data_2 )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data_2 )
).

Definition solver_return_wit_3 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  `(Inhabited (Z * Z)) (PreH1 : (d > (2 * h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))),
  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  (“ ((-1) = (-1)) ”
  &&  “ (Spec n d h (@None (@list (Z * Z))) ) ”
  &&  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) ))
  ||
  (EX (edges: (@list (Z * Z)))  (eu_data: (@list Z))  (ev_data: (@list Z)) ,
  “ (Spec n d h ((@Some (@list (Z * Z))) (edges)) ) ”
  &&  “ ((-1) = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = ((@fst Z Z) ((Znth i edges inhabitant)))) /\ ((Znth i ev_data 0) = ((@snd Z Z) ((Znth i edges inhabitant)))))) ”
  &&  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data ))
.

Definition solver_return_wit_4 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z)  `(Inhabited (Z * Z)) (PreH1 : (n > 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h ))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1 ))),
  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )
|--
  (“ ((-1) = (-1)) ”
  &&  “ (Spec n d h (@None (@list (Z * Z))) ) ”
  &&  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) ))
  ||
  (EX (edges: (@list (Z * Z)))  (eu_data: (@list Z))  (ev_data: (@list Z)) ,
  “ (Spec n d h ((@Some (@list (Z * Z))) (edges)) ) ”
  &&  “ ((-1) = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = ((@fst Z Z) ((Znth i edges inhabitant)))) /\ ((Znth i ev_data 0) = ((@snd Z Z) ((Znth i edges inhabitant)))))) ”
  &&  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data ))
.

Definition solver_partial_solve_wit_1 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ (i < h) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= h) ”
  &&  “ (count = i) ”
  &&  “ (next = (i + 2 )) ”
  &&  “ (last = (i + 1 )) ”
  &&  “ (((@Zlength Z) (eu_data)) = count) ”
  &&  “ (((@Zlength Z) (ev_data)) = count) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) )) ”
  &&  (((eu + (count * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
.

Definition solver_partial_solve_wit_2 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2 ))) (PreH12 : (last = (i + 1 ))) (PreH13 : (((@Zlength Z) (eu_data)) = count)) (PreH14 : (((@Zlength Z) (ev_data)) = count)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ (i < h) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= h) ”
  &&  “ (count = i) ”
  &&  “ (next = (i + 2 )) ”
  &&  “ (last = (i + 1 )) ”
  &&  “ (((@Zlength Z) (eu_data)) = count) ”
  &&  “ (((@Zlength Z) (ev_data)) = count) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) )) ”
  &&  (((ev + (count * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
.

Definition solver_partial_solve_wit_3 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (0 < i)) (PreH13 : (last = ((h + i ) + 1 ))) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ (i < (d - h )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (d - h )) ”
  &&  “ (count = (h + i )) ”
  &&  “ (next = ((h + i ) + 2 )) ”
  &&  “ (0 < i) ”
  &&  “ (last = ((h + i ) + 1 )) ”
  &&  “ (((@Zlength Z) (eu_data)) = count) ”
  &&  “ (((@Zlength Z) (ev_data)) = count) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) )) ”
  &&  (((eu + (count * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
.

Definition solver_partial_solve_wit_4 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (i = 0)) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ (i < (d - h )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (d - h )) ”
  &&  “ (count = (h + i )) ”
  &&  “ (next = ((h + i ) + 2 )) ”
  &&  “ (i = 0) ”
  &&  “ (last = 1) ”
  &&  “ (((@Zlength Z) (eu_data)) = count) ”
  &&  “ (((@Zlength Z) (ev_data)) = count) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) )) ”
  &&  (((eu + (count * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
.

Definition solver_partial_solve_wit_5 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (0 < i)) (PreH13 : (last = ((h + i ) + 1 ))) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ (i < (d - h )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (d - h )) ”
  &&  “ (count = (h + i )) ”
  &&  “ (next = ((h + i ) + 2 )) ”
  &&  “ (0 < i) ”
  &&  “ (last = ((h + i ) + 1 )) ”
  &&  “ (((@Zlength Z) (eu_data)) = count) ”
  &&  “ (((@Zlength Z) (ev_data)) = count) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) )) ”
  &&  (((ev + (count * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
.

Definition solver_partial_solve_wit_6 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (i: Z) (count: Z) (next: Z) (last: Z)  (PreH1 : (i < (d - h ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (0 <= i)) (PreH9 : (i <= (d - h ))) (PreH10 : (count = (h + i ))) (PreH11 : (next = ((h + i ) + 2 ))) (PreH12 : (i = 0)) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Z) (eu_data)) = count)) (PreH15 : (((@Zlength Z) (ev_data)) = count)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ (i < (d - h )) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (d - h )) ”
  &&  “ (count = (h + i )) ”
  &&  “ (next = ((h + i ) + 2 )) ”
  &&  “ (i = 0) ”
  &&  “ (last = 1) ”
  &&  “ (((@Zlength Z) (eu_data)) = count) ”
  &&  “ (((@Zlength Z) (ev_data)) = count) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) )) ”
  &&  (((ev + (count * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (last) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
.

Definition solver_partial_solve_wit_7 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ (next <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (d <= count) ”
  &&  “ (count <= (n - 1 )) ”
  &&  “ (next = (count + 2 )) ”
  &&  “ (d = h) ”
  &&  “ (last = 1) ”
  &&  “ (d = h) ”
  &&  “ (attach = 2) ”
  &&  “ (((@Zlength Z) (eu_data)) = count) ”
  &&  “ (((@Zlength Z) (ev_data)) = count) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) )) ”
  &&  (((eu + (count * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
.

Definition solver_partial_solve_wit_8 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.undef_seg eu count (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ (next <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (d <= count) ”
  &&  “ (count <= (n - 1 )) ”
  &&  “ (next = (count + 2 )) ”
  &&  “ (d <> h) ”
  &&  “ (last = (d + 1 )) ”
  &&  “ (d <> h) ”
  &&  “ (attach = 1) ”
  &&  “ (((@Zlength Z) (eu_data)) = count) ”
  &&  “ (((@Zlength Z) (ev_data)) = count) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) )) ”
  &&  (((eu + (count * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 count eu_data )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
.

Definition solver_partial_solve_wit_9 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ (next <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (d <= count) ”
  &&  “ (count <= (n - 1 )) ”
  &&  “ (next = (count + 2 )) ”
  &&  “ (d = h) ”
  &&  “ (last = 1) ”
  &&  “ (d = h) ”
  &&  “ (attach = 2) ”
  &&  “ (((@Zlength Z) (eu_data)) = count) ”
  &&  “ (((@Zlength Z) (ev_data)) = count) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) )) ”
  &&  (((ev + (count * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
.

Definition solver_partial_solve_wit_10 :=
forall (n: Z) (d: Z) (h: Z) (eu: Z) (ev: Z) (eu_data: (@list Z)) (ev_data: (@list Z)) (count: Z) (next: Z) (last: Z) (attach: Z)  (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1 ))) (PreH7 : (Feasible n d h )) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1 ))) (PreH10 : (next = (count + 2 ))) (PreH11 : (d <> h)) (PreH12 : (last = (d + 1 ))) (PreH13 : (d <> h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Z) (eu_data)) = count)) (PreH16 : (((@Zlength Z) (ev_data)) = count)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) ))),
  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
  **  (IntArray.undef_seg ev count (n - 1 ) )
|--
  “ (next <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  “ (Feasible n d h ) ”
  &&  “ (d <= count) ”
  &&  “ (count <= (n - 1 )) ”
  &&  “ (next = (count + 2 )) ”
  &&  “ (d <> h) ”
  &&  “ (last = (d + 1 )) ”
  &&  “ (d <> h) ”
  &&  “ (attach = 1) ”
  &&  “ (((@Zlength Z) (eu_data)) = count) ”
  &&  “ (((@Zlength Z) (ev_data)) = count) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data 0) (Znth k ev_data 0) )) ”
  &&  (((ev + (count * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ev (count + 1 ) (n - 1 ) )
  **  (IntArray.seg eu 0 (count + 1 ) ((@app Z) (eu_data) (((@cons Z) (attach) ((@nil Z))))) )
  **  (IntArray.undef_seg eu (count + 1 ) (n - 1 ) )
  **  (IntArray.seg ev 0 count ev_data )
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
Axiom proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Axiom proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Axiom proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Axiom proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Axiom proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Axiom proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Axiom proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Axiom proof_of_solver_safety_wit_26 : solver_safety_wit_26.
Axiom proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Axiom proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Axiom proof_of_solver_safety_wit_29 : solver_safety_wit_29.
Axiom proof_of_solver_safety_wit_30 : solver_safety_wit_30.
Axiom proof_of_solver_safety_wit_31 : solver_safety_wit_31.
Axiom proof_of_solver_safety_wit_32 : solver_safety_wit_32.
Axiom proof_of_solver_safety_wit_33 : solver_safety_wit_33.
Axiom proof_of_solver_safety_wit_34 : solver_safety_wit_34.
Axiom proof_of_solver_safety_wit_35 : solver_safety_wit_35.
Axiom proof_of_solver_safety_wit_36 : solver_safety_wit_36.
Axiom proof_of_solver_safety_wit_37 : solver_safety_wit_37.
Axiom proof_of_solver_safety_wit_38 : solver_safety_wit_38.
Axiom proof_of_solver_safety_wit_39 : solver_safety_wit_39.
Axiom proof_of_solver_safety_wit_40 : solver_safety_wit_40.
Axiom proof_of_solver_safety_wit_41 : solver_safety_wit_41.
Axiom proof_of_solver_safety_wit_42 : solver_safety_wit_42.
Axiom proof_of_solver_safety_wit_43 : solver_safety_wit_43.
Axiom proof_of_solver_safety_wit_44 : solver_safety_wit_44.
Axiom proof_of_solver_safety_wit_45 : solver_safety_wit_45.
Axiom proof_of_solver_safety_wit_46 : solver_safety_wit_46.
Axiom proof_of_solver_safety_wit_47 : solver_safety_wit_47.
Axiom proof_of_solver_safety_wit_48 : solver_safety_wit_48.
Axiom proof_of_solver_safety_wit_49 : solver_safety_wit_49.
Axiom proof_of_solver_safety_wit_50 : solver_safety_wit_50.
Axiom proof_of_solver_safety_wit_51 : solver_safety_wit_51.
Axiom proof_of_solver_entail_wit_1_1 : solver_entail_wit_1_1.
Axiom proof_of_solver_entail_wit_1_2 : solver_entail_wit_1_2.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Axiom proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_return_wit_4 : solver_return_wit_4.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.
Axiom proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10.

End VC_Correct.
