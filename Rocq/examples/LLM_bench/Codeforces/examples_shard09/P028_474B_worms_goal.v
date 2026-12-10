From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i64; i32;  * i32;  * i64], void)%ctype :=
  fun F =>
ALL (pile_sizes: (@list Z)),
ALL (worm_queries: (@list Z)),
HoareFun ([ * i32; i32;  * i64; i32;  * i32;  * i64], void)%ctype
  (fun '((_ as piles), ((_ as n), ((_ as queries), ((_ as m), ((_ as out), (_ as pre)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i pile_sizes 0)) /\ ((Znth i pile_sizes 0) <= 1000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (1 <= (Znth i worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.full_shape pre (n + 1 ) )))
  (fun '((_ as piles), ((_ as n), ((_ as queries), ((_ as m), ((_ as out), (_ as pre)))))) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ (Spec pile_sizes worm_queries result ) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full out m result )
  **  (Int64Array.full_shape pre (n + 1 ) )))
  F.
End solver.
Module locate_pile.
Definition default : naive_C_Rules.Spec ([ * i64; i32; i64], i32)%ctype :=
  fun F =>
ALL (pile_sizes: (@list Z)),
ALL (prefix: (@list Z)),
HoareFun ([ * i64; i32; i64], i32)%ctype
  (fun '((_ as pre), ((_ as n), (_ as q))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (((@Zlength Z) (prefix)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= (Znth n prefix 0)) ”
  &&  “ (PrefixSums pile_sizes prefix ) ”
  &&  (Int64Array.full pre (n + 1 ) prefix )))
  (fun '((_ as pre), ((_ as n), (_ as q))) retval =>
  (“ (PileIndex pile_sizes q retval ) ”
  &&  (Int64Array.full pre (n + 1 ) prefix )))
  F.
End locate_pile.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module locate_pile.
Definition default : Assertion :=
  func_ptr_spec ( &( "locate_pile" ) ) Specs.locate_pile.default.
End locate_pile.
End FnPtrSpec.

(*----- Function locate_pile -----*)

Definition locate_pile_safety_wit_1 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (pile_sizes)))) (PreH4 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : (1 <= q)) (PreH7 : (q <= (Znth n prefix 0))) (PreH8 : (PrefixSums pile_sizes prefix )),
  ((( &( "lo" ) )) # Int  |->_)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition locate_pile_safety_wit_2 :=
(
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (pile_sizes)))) (PreH5 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : (PrefixSums pile_sizes prefix )) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n prefix 0))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH14 : (q <= (Znth hi prefix 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ ((lo + ((hi - lo ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + ((hi - lo ) ÷ 2 ) )) ”
) \/
(
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (pile_sizes)))) (PreH5 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : (PrefixSums pile_sizes prefix )) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n prefix 0))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH14 : (q <= (Znth hi prefix 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ ((lo + ((hi - lo ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + ((hi - lo ) ÷ 2 ) )) ”
).

Definition locate_pile_safety_wit_2_split_goal_1 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (pile_sizes)))) (PreH5 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : (PrefixSums pile_sizes prefix )) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n prefix 0))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH14 : (q <= (Znth hi prefix 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ ((lo + ((hi - lo ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition locate_pile_safety_wit_2_split_goal_2 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (pile_sizes)))) (PreH5 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : (PrefixSums pile_sizes prefix )) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n prefix 0))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH14 : (q <= (Znth hi prefix 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ ((INT_MIN) <= (lo + ((hi - lo ) ÷ 2 ) )) ”
.

Definition locate_pile_safety_wit_3 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (pile_sizes)))) (PreH5 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : (PrefixSums pile_sizes prefix )) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n prefix 0))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH14 : (q <= (Znth hi prefix 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (((hi - lo ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition locate_pile_safety_wit_4 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (pile_sizes)))) (PreH5 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : (PrefixSums pile_sizes prefix )) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n prefix 0))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH14 : (q <= (Znth hi prefix 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ ((hi - lo ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (hi - lo )) ”
.

Definition locate_pile_safety_wit_5 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (pile_sizes)))) (PreH5 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : (PrefixSums pile_sizes prefix )) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n prefix 0))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH14 : (q <= (Znth hi prefix 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition locate_pile_safety_wit_6 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + ((hi - lo ) ÷ 2 ) ) prefix 0) < q)) (PreH2 : (lo <= (lo + ((hi - lo ) ÷ 2 ) ))) (PreH3 : ((lo + ((hi - lo ) ÷ 2 ) ) < hi)) (PreH4 : (q <= INT64_MAX)) (PreH5 : (q >= INT64_MIN)) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (lo < hi)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength Z) (pile_sizes)))) (PreH12 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH14 : (PrefixSums pile_sizes prefix )) (PreH15 : (1 <= q)) (PreH16 : (q <= (Znth n prefix 0))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= hi)) (PreH19 : (hi <= n)) (PreH20 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH21 : (q <= (Znth hi prefix 0))),
  (Int64Array.full pre (n + 1 ) prefix )
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "mid" ) )) # Int  |-> (lo + ((hi - lo ) ÷ 2 ) ))
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int64  |-> q)
|--
  “ (((lo + ((hi - lo ) ÷ 2 ) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((lo + ((hi - lo ) ÷ 2 ) ) + 1 )) ”
.

Definition locate_pile_safety_wit_7 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + ((hi - lo ) ÷ 2 ) ) prefix 0) < q)) (PreH2 : (lo <= (lo + ((hi - lo ) ÷ 2 ) ))) (PreH3 : ((lo + ((hi - lo ) ÷ 2 ) ) < hi)) (PreH4 : (q <= INT64_MAX)) (PreH5 : (q >= INT64_MIN)) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (lo < hi)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength Z) (pile_sizes)))) (PreH12 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH14 : (PrefixSums pile_sizes prefix )) (PreH15 : (1 <= q)) (PreH16 : (q <= (Znth n prefix 0))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= hi)) (PreH19 : (hi <= n)) (PreH20 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH21 : (q <= (Znth hi prefix 0))),
  (Int64Array.full pre (n + 1 ) prefix )
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "mid" ) )) # Int  |-> (lo + ((hi - lo ) ÷ 2 ) ))
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int64  |-> q)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition locate_pile_entail_wit_1 :=
(
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (pile_sizes)))) (PreH4 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : (1 <= q)) (PreH7 : (q <= (Znth n prefix 0))) (PreH8 : (PrefixSums pile_sizes prefix )),
  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (((@Zlength Z) (prefix)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ (PrefixSums pile_sizes prefix ) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= (Znth n prefix 0)) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= n) ”
  &&  “ ((Znth (1 - 1 ) prefix 0) < q) ”
  &&  “ (q <= (Znth n prefix 0)) ”
  &&  (Int64Array.full pre (n + 1 ) prefix )
) \/
(
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (n: Z) (q: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (pile_sizes)))) (PreH4 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : (1 <= q)) (PreH7 : (q <= (Znth n prefix 0))) (PreH8 : (PrefixSums pile_sizes prefix )),
  TT && emp 
|--
  “ ((Znth (1 - 1 ) prefix 0) < q) ”
  &&  emp
).

Definition locate_pile_entail_wit_1_split_goal_1 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (n: Z) (q: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (pile_sizes)))) (PreH4 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : (1 <= q)) (PreH7 : (q <= (Znth n prefix 0))) (PreH8 : (PrefixSums pile_sizes prefix )),
  ((Znth (1 - 1 ) prefix 0) < q)
.

Definition locate_pile_entail_wit_2 :=
(
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (pile_sizes)))) (PreH5 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : (PrefixSums pile_sizes prefix )) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n prefix 0))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH14 : (q <= (Znth hi prefix 0))),
  ((( &( "mid" ) )) # Int  |-> (lo + ((hi - lo ) ÷ 2 ) ))
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (lo <= (lo + ((hi - lo ) ÷ 2 ) )) ”
  &&  “ ((lo + ((hi - lo ) ÷ 2 ) ) < hi) ”
  &&  “ (q <= INT64_MAX) ”
  &&  “ (q >= INT64_MIN) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (lo < hi) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (((@Zlength Z) (prefix)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ (PrefixSums pile_sizes prefix ) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= (Znth n prefix 0)) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi <= n) ”
  &&  “ ((Znth (lo - 1 ) prefix 0) < q) ”
  &&  “ (q <= (Znth hi prefix 0)) ”
  &&  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "mid" ) )) # Int  |-> (lo + ((hi - lo ) ÷ 2 ) ))
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  (Int64Array.full pre (n + 1 ) prefix )
) \/
(
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (q <= INT64_MAX)) (PreH2 : (q >= INT64_MIN)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + ((hi - lo ) ÷ 2 ) ) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + ((hi - lo ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (lo < hi)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (n = ((@Zlength Z) (pile_sizes)))) (PreH15 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH17 : (PrefixSums pile_sizes prefix )) (PreH18 : (1 <= q)) (PreH19 : (q <= (Znth n prefix 0))) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH24 : (q <= (Znth hi prefix 0))),
  TT && emp 
|--
  “ ((lo + ((hi - lo ) ÷ 2 ) ) < hi) ”
  &&  “ (lo <= (lo + ((hi - lo ) ÷ 2 ) )) ”
  &&  emp
).

Definition locate_pile_entail_wit_2_split_goal_1 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (q <= INT64_MAX)) (PreH2 : (q >= INT64_MIN)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + ((hi - lo ) ÷ 2 ) ) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + ((hi - lo ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (lo < hi)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (n = ((@Zlength Z) (pile_sizes)))) (PreH15 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH17 : (PrefixSums pile_sizes prefix )) (PreH18 : (1 <= q)) (PreH19 : (q <= (Znth n prefix 0))) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH24 : (q <= (Znth hi prefix 0))),
  ((lo + ((hi - lo ) ÷ 2 ) ) < hi)
.

Definition locate_pile_entail_wit_2_split_goal_2 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (q <= INT64_MAX)) (PreH2 : (q >= INT64_MIN)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + ((hi - lo ) ÷ 2 ) ) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + ((hi - lo ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (lo < hi)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (n = ((@Zlength Z) (pile_sizes)))) (PreH15 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH17 : (PrefixSums pile_sizes prefix )) (PreH18 : (1 <= q)) (PreH19 : (q <= (Znth n prefix 0))) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH24 : (q <= (Znth hi prefix 0))),
  (lo <= (lo + ((hi - lo ) ÷ 2 ) ))
.

Definition locate_pile_entail_wit_3_1 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + ((hi - lo ) ÷ 2 ) ) prefix 0) >= q)) (PreH2 : (lo <= (lo + ((hi - lo ) ÷ 2 ) ))) (PreH3 : ((lo + ((hi - lo ) ÷ 2 ) ) < hi)) (PreH4 : (q <= INT64_MAX)) (PreH5 : (q >= INT64_MIN)) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (lo < hi)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength Z) (pile_sizes)))) (PreH12 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH14 : (PrefixSums pile_sizes prefix )) (PreH15 : (1 <= q)) (PreH16 : (q <= (Znth n prefix 0))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= hi)) (PreH19 : (hi <= n)) (PreH20 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH21 : (q <= (Znth hi prefix 0))),
  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (((@Zlength Z) (prefix)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ (PrefixSums pile_sizes prefix ) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= (Znth n prefix 0)) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= (lo + ((hi - lo ) ÷ 2 ) )) ”
  &&  “ ((lo + ((hi - lo ) ÷ 2 ) ) <= n) ”
  &&  “ ((Znth (lo - 1 ) prefix 0) < q) ”
  &&  “ (q <= (Znth (lo + ((hi - lo ) ÷ 2 ) ) prefix 0)) ”
  &&  (Int64Array.full pre (n + 1 ) prefix )
.

Definition locate_pile_entail_wit_3_2 :=
(
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + ((hi - lo ) ÷ 2 ) ) prefix 0) < q)) (PreH2 : (lo <= (lo + ((hi - lo ) ÷ 2 ) ))) (PreH3 : ((lo + ((hi - lo ) ÷ 2 ) ) < hi)) (PreH4 : (q <= INT64_MAX)) (PreH5 : (q >= INT64_MIN)) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (lo < hi)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength Z) (pile_sizes)))) (PreH12 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH14 : (PrefixSums pile_sizes prefix )) (PreH15 : (1 <= q)) (PreH16 : (q <= (Znth n prefix 0))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= hi)) (PreH19 : (hi <= n)) (PreH20 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH21 : (q <= (Znth hi prefix 0))),
  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (((@Zlength Z) (prefix)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ (PrefixSums pile_sizes prefix ) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= (Znth n prefix 0)) ”
  &&  “ (1 <= ((lo + ((hi - lo ) ÷ 2 ) ) + 1 )) ”
  &&  “ (((lo + ((hi - lo ) ÷ 2 ) ) + 1 ) <= hi) ”
  &&  “ (hi <= n) ”
  &&  “ ((Znth (((lo + ((hi - lo ) ÷ 2 ) ) + 1 ) - 1 ) prefix 0) < q) ”
  &&  “ (q <= (Znth hi prefix 0)) ”
  &&  (Int64Array.full pre (n + 1 ) prefix )
) \/
(
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + ((hi - lo ) ÷ 2 ) ) prefix 0) < q)) (PreH2 : (lo <= (lo + ((hi - lo ) ÷ 2 ) ))) (PreH3 : ((lo + ((hi - lo ) ÷ 2 ) ) < hi)) (PreH4 : (q <= INT64_MAX)) (PreH5 : (q >= INT64_MIN)) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (lo < hi)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength Z) (pile_sizes)))) (PreH12 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH14 : (PrefixSums pile_sizes prefix )) (PreH15 : (1 <= q)) (PreH16 : (q <= (Znth n prefix 0))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= hi)) (PreH19 : (hi <= n)) (PreH20 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH21 : (q <= (Znth hi prefix 0))),
  TT && emp 
|--
  “ ((Znth (((lo + ((hi - lo ) ÷ 2 ) ) + 1 ) - 1 ) prefix 0) < q) ”
  &&  emp
).

Definition locate_pile_entail_wit_3_2_split_goal_1 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + ((hi - lo ) ÷ 2 ) ) prefix 0) < q)) (PreH2 : (lo <= (lo + ((hi - lo ) ÷ 2 ) ))) (PreH3 : ((lo + ((hi - lo ) ÷ 2 ) ) < hi)) (PreH4 : (q <= INT64_MAX)) (PreH5 : (q >= INT64_MIN)) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (lo < hi)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength Z) (pile_sizes)))) (PreH12 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH14 : (PrefixSums pile_sizes prefix )) (PreH15 : (1 <= q)) (PreH16 : (q <= (Znth n prefix 0))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= hi)) (PreH19 : (hi <= n)) (PreH20 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH21 : (q <= (Znth hi prefix 0))),
  ((Znth (((lo + ((hi - lo ) ÷ 2 ) ) + 1 ) - 1 ) prefix 0) < q)
.

Definition locate_pile_return_wit_1 :=
(
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (pile_sizes)))) (PreH5 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : (PrefixSums pile_sizes prefix )) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n prefix 0))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH14 : (q <= (Znth hi prefix 0))),
  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (PileIndex pile_sizes q lo ) ”
  &&  (Int64Array.full pre (n + 1 ) prefix )
) \/
(
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (pile_sizes)))) (PreH5 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : (PrefixSums pile_sizes prefix )) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n prefix 0))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH14 : (q <= (Znth hi prefix 0))),
  TT && emp 
|--
  “ (PileIndex pile_sizes q lo ) ”
  &&  emp
).

Definition locate_pile_return_wit_1_split_goal_1 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (pile_sizes)))) (PreH5 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : (PrefixSums pile_sizes prefix )) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n prefix 0))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH14 : (q <= (Znth hi prefix 0))),
  (PileIndex pile_sizes q lo )
.

Definition locate_pile_partial_solve_wit_1 :=
forall (pile_sizes: (@list Z)) (prefix: (@list Z)) (pre: Z) (n: Z) (q: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <= (lo + ((hi - lo ) ÷ 2 ) ))) (PreH2 : ((lo + ((hi - lo ) ÷ 2 ) ) < hi)) (PreH3 : (q <= INT64_MAX)) (PreH4 : (q >= INT64_MIN)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (lo < hi)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (n = ((@Zlength Z) (pile_sizes)))) (PreH11 : (((@Zlength Z) (prefix)) = (n + 1 ))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH13 : (PrefixSums pile_sizes prefix )) (PreH14 : (1 <= q)) (PreH15 : (q <= (Znth n prefix 0))) (PreH16 : (1 <= lo)) (PreH17 : (lo <= hi)) (PreH18 : (hi <= n)) (PreH19 : ((Znth (lo - 1 ) prefix 0) < q)) (PreH20 : (q <= (Znth hi prefix 0))),
  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (lo <= (lo + ((hi - lo ) ÷ 2 ) )) ”
  &&  “ ((lo + ((hi - lo ) ÷ 2 ) ) < hi) ”
  &&  “ (q <= INT64_MAX) ”
  &&  “ (q >= INT64_MIN) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (lo < hi) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (((@Zlength Z) (prefix)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ (PrefixSums pile_sizes prefix ) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= (Znth n prefix 0)) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi <= n) ”
  &&  “ ((Znth (lo - 1 ) prefix 0) < q) ”
  &&  “ (q <= (Znth hi prefix 0)) ”
  &&  (((pre + ((lo + ((hi - lo ) ÷ 2 ) ) * sizeof(INT64)))) # Int64  |-> (Znth (lo + ((hi - lo ) ÷ 2 ) ) prefix 0))
  **  (Int64Array.missing_i pre (lo + ((hi - lo ) ÷ 2 ) ) 0 (n + 1 ) prefix )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (old_pre0: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))),
  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> old_pre0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (old_pre0: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))),
  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> old_pre0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSumsPrefix pile_sizes ((@cons Z) (0) ((@nil Z))) )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 1 ((@cons Z) (0) ((@nil Z))) )
  **  (Int64Array.seg_shape pre 1 (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix )),
  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix )),
  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix )),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (prefix) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
|--
  “ (((Znth (i - 0 ) prefix 0) + (Znth i pile_sizes 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) prefix 0) + (Znth i pile_sizes 0) )) ”
) \/
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix )),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (prefix) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
|--
  “ (((Znth (i - 0 ) prefix 0) + (Znth i pile_sizes 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - 0 ) prefix 0) + (Znth i pile_sizes 0) )) ”
).

Definition solver_safety_wit_6_split_goal_1 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix )),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (prefix) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
|--
  “ (((Znth (i - 0 ) prefix 0) + (Znth i pile_sizes 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_6_split_goal_2 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix )),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (prefix) (((@cons Z) (old_next) ((@nil Z))))) )
  **  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
|--
  “ ((INT64_MIN) <= ((Znth (i - 0 ) prefix 0) + (Znth i pile_sizes 0) )) ”
.

Definition solver_safety_wit_7 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix_next: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix_next)) = (i + 2 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix_next )),
  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 (i + 2 ) prefix_next )
  **  (Int64Array.seg_shape pre (i + 2 ) (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix_next: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix_next)) = (i + 2 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix_next )),
  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 (i + 2 ) prefix_next )
  **  (Int64Array.seg_shape pre (i + 2 ) (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes prefix )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (result_next: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes prefix )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (((@Zlength Z) (result_next)) = (i + 1 ))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result_next 0) ))),
  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.seg out 0 (i + 1 ) result_next )
  **  (IntArray.seg_shape out (i + 1 ) m )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (result_next: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes prefix )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (((@Zlength Z) (result_next)) = (i + 1 ))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result_next 0) ))),
  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.seg out 0 (i + 1 ) result_next )
  **  (IntArray.seg_shape out (i + 1 ) m )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i pile_sizes 0)) /\ ((Znth i pile_sizes 0) <= 1000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (1 <= (Znth i worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.full_shape pre (n + 1 ) )
|--
  EX (old_pre0: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> old_pre0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
.

Definition solver_entail_wit_2 :=
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (PrefixSumsPrefix pile_sizes ((@cons Z) (0) ((@nil Z))) ) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 1 ((@cons Z) (0) ((@nil Z))) )
  **  (Int64Array.seg_shape pre 1 (n + 1 ) )
) \/
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (pre: Z)  (PreH1 : (0 <= INT64_MAX)) (PreH2 : (0 >= INT64_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH9 : (Pre pile_sizes worm_queries )) (PreH10 : (n = ((@Zlength Z) (pile_sizes)))) (PreH11 : (m = ((@Zlength Z) (worm_queries)))),
  (IntArray.full_shape out m )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
|--
  “ (PrefixSumsPrefix pile_sizes ((@cons Z) (0) ((@nil Z))) ) ”
  &&  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 1 ((@cons Z) (0) ((@nil Z))) )
  **  (Int64Array.seg_shape pre 1 (n + 1 ) )
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (pre: Z)  (PreH1 : (0 <= INT64_MAX)) (PreH2 : (0 >= INT64_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH9 : (Pre pile_sizes worm_queries )) (PreH10 : (n = ((@Zlength Z) (pile_sizes)))) (PreH11 : (m = ((@Zlength Z) (worm_queries)))),
  (IntArray.full_shape out m )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
|--
  “ (PrefixSumsPrefix pile_sizes ((@cons Z) (0) ((@nil Z))) ) ”
.

Definition solver_entail_wit_2_split_goal_spatial :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (pre: Z)  (PreH1 : (0 <= INT64_MAX)) (PreH2 : (0 >= INT64_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100000)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH9 : (Pre pile_sizes worm_queries )) (PreH10 : (n = ((@Zlength Z) (pile_sizes)))) (PreH11 : (m = ((@Zlength Z) (worm_queries)))),
  (IntArray.full_shape out m )
  **  (((pre + (0 * sizeof(INT64)))) # Int64  |-> 0)
  **  (Int64Array.missing_i_shape pre 0 0 (n + 1 ) )
|--
  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 1 ((@cons Z) (0) ((@nil Z))) )
  **  (Int64Array.seg_shape pre 1 (n + 1 ) )
.

Definition solver_entail_wit_3 :=
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSumsPrefix pile_sizes ((@cons Z) (0) ((@nil Z))) )),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 1 ((@cons Z) (0) ((@nil Z))) )
  **  (Int64Array.seg_shape pre 1 (n + 1 ) )
|--
  EX (prefix: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (prefix)) = (0 + 1 )) ”
  &&  “ (PrefixSumsPrefix pile_sizes prefix ) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 (0 + 1 ) prefix )
  **  (Int64Array.seg_shape pre (0 + 1 ) (n + 1 ) )
) \/
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (pre: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSumsPrefix pile_sizes ((@cons Z) (0) ((@nil Z))) )),
  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 1 ((@cons Z) (0) ((@nil Z))) )
|--
  EX (prefix: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (prefix)) = (0 + 1 )) ”
  &&  “ (PrefixSumsPrefix pile_sizes prefix ) ”
  &&  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 (0 + 1 ) prefix )
).

Definition solver_entail_wit_4 :=
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH14 : (PrefixSumsPrefix pile_sizes prefix )),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  (Int64Array.seg_shape pre (i + 1 ) (n + 1 ) )
|--
  EX (prefix_2: (@list Z))  (old_next: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (prefix_2)) = (i + 1 )) ”
  &&  “ (PrefixSumsPrefix pile_sizes prefix_2 ) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix_2 )
  **  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
) \/
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH14 : (PrefixSumsPrefix pile_sizes prefix )),
  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (IntArray.full_shape out m )
|--
  (IntArray.full_shape out m )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
).

Definition solver_entail_wit_4_split_goal_spatial :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH14 : (PrefixSumsPrefix pile_sizes prefix )),
  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
  **  (IntArray.full_shape out m )
|--
  (IntArray.full_shape out m )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
.

Definition solver_entail_wit_5 :=
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) prefix 0) + (Znth i pile_sizes 0) )) (((@app Z) (prefix) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
|--
  EX (prefix_next: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (prefix_next)) = (i + 2 )) ”
  &&  “ (PrefixSumsPrefix pile_sizes prefix_next ) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 (i + 2 ) prefix_next )
  **  (Int64Array.seg_shape pre (i + 2 ) (n + 1 ) )
) \/
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix )),
  (Int64Array.full pre ((i + 1 ) + 1 ) ((@replace_Znth Z) ((i + 1 )) (((Znth (i - 0 ) prefix 0) + (Znth i pile_sizes 0) )) (((@app Z) (prefix) (((@cons Z) (old_next) ((@nil Z))))))) )
  **  (IntArray.full_shape out m )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
|--
  EX (prefix_next: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (prefix_next)) = (i + 2 )) ”
  &&  “ (PrefixSumsPrefix pile_sizes prefix_next ) ”
  &&  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 (i + 2 ) prefix_next )
  **  (Int64Array.seg_shape pre (i + 2 ) (n + 1 ) )
).

Definition solver_entail_wit_6 :=
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix_next: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix_next)) = (i + 2 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix_next )),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 (i + 2 ) prefix_next )
  **  (Int64Array.seg_shape pre (i + 2 ) (n + 1 ) )
|--
  EX (prefix: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (prefix)) = ((i + 1 ) + 1 )) ”
  &&  “ (PrefixSumsPrefix pile_sizes prefix ) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) prefix )
  **  (Int64Array.seg_shape pre ((i + 1 ) + 1 ) (n + 1 ) )
) \/
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (pre: Z) (prefix_next: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix_next)) = (i + 2 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix_next )),
  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 (i + 2 ) prefix_next )
|--
  EX (prefix: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (prefix)) = ((i + 1 ) + 1 )) ”
  &&  “ (PrefixSumsPrefix pile_sizes prefix ) ”
  &&  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) prefix )
).

Definition solver_entail_wit_7 :=
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH14 : (PrefixSumsPrefix pile_sizes prefix )),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  (Int64Array.seg_shape pre (i + 1 ) (n + 1 ) )
|--
  EX (prefix_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (PrefixSums pile_sizes prefix_2 ) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.full pre (n + 1 ) prefix_2 )
) \/
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH14 : (PrefixSumsPrefix pile_sizes prefix )),
  TT && emp 
|--
  “ (PrefixSums pile_sizes prefix ) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (prefix: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH14 : (PrefixSumsPrefix pile_sizes prefix )),
  (PrefixSums pile_sizes prefix )
.

Definition solver_entail_wit_8 :=
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes prefix )),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  EX (prefix_2: (@list Z))  (result: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (PrefixSums pile_sizes prefix_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (((@Zlength Z) (result)) = 0) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 0)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) )) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.seg out 0 0 result )
  **  (IntArray.seg_shape out 0 m )
  **  (Int64Array.full pre (n + 1 ) prefix_2 )
) \/
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (prefix: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes prefix )),
  (IntArray.full_shape out m )
|--
  “ forall (j : Z), (((0 <= j) /\ (j < 0)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j (@nil Z) 0) )) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  (IntArray.seg_shape out 0 m )
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (prefix: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes prefix )),
  (IntArray.full_shape out m )
|--
  “ forall (j : Z), (((0 <= j) /\ (j < 0)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j (@nil Z) 0) )) ”
.

Definition solver_entail_wit_8_split_goal_2 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (prefix: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes prefix )),
  (IntArray.full_shape out m )
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
.

Definition solver_entail_wit_8_split_goal_spatial :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (prefix: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes prefix )),
  (IntArray.full_shape out m )
|--
  (IntArray.seg_shape out 0 m )
.

Definition solver_entail_wit_9 :=
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (result: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes prefix )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Z) (result)) = i)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.seg out 0 i result )
  **  (IntArray.seg_shape out i m )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  EX (prefix_2: (@list Z))  (result_2: (@list Z))  (old_out: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (PrefixSums pile_sizes prefix_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (((@Zlength Z) (result_2)) = i) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result_2 0) )) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.seg out 0 i result_2 )
  **  (((out + (i * sizeof(INT)))) # Int  |-> old_out)
  **  (IntArray.missing_i_shape out i i m )
  **  (Int64Array.full pre (n + 1 ) prefix_2 )
) \/
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (prefix: (@list Z)) (result: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes prefix )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Z) (result)) = i)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (IntArray.seg_shape out (i + 1 ) m )
|--
  (IntArray.missing_i_shape out i i m )
).

Definition solver_entail_wit_9_split_goal_spatial :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (prefix: (@list Z)) (result: (@list Z)) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes prefix )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Z) (result)) = i)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (IntArray.seg_shape out (i + 1 ) m )
|--
  (IntArray.missing_i_shape out i i m )
.

Definition solver_entail_wit_10 :=
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (result: (@list Z)) (old_out: Z) (i: Z) (retval: Z)  (PreH1 : (PileIndex pile_sizes (Znth i worm_queries 0) retval )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes prefix )) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (((@Zlength Z) (result)) = i)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (IntArray.full out (i + 1 ) ((@replace_Znth Z) (i) (retval) (((@app Z) (result) (((@cons Z) (old_out) ((@nil Z))))))) )
  **  (Int64Array.full pre (n + 1 ) prefix )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full piles n pile_sizes )
  **  (IntArray.missing_i_shape out i i m )
|--
  EX (prefix_2: (@list Z))  (result_next: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (PrefixSums pile_sizes prefix_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (((@Zlength Z) (result_next)) = (i + 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result_next 0) )) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.seg out 0 (i + 1 ) result_next )
  **  (IntArray.seg_shape out (i + 1 ) m )
  **  (Int64Array.full pre (n + 1 ) prefix_2 )
) \/
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (out: Z) (prefix: (@list Z)) (result: (@list Z)) (old_out: Z) (i: Z) (retval: Z)  (PreH1 : (PileIndex pile_sizes (Znth i worm_queries 0) retval )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes prefix )) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (((@Zlength Z) (result)) = i)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (IntArray.full out (i + 1 ) ((@replace_Znth Z) (i) (retval) (((@app Z) (result) (((@cons Z) (old_out) ((@nil Z))))))) )
  **  (IntArray.missing_i_shape out i i m )
|--
  EX (result_next: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (PrefixSums pile_sizes prefix ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (((@Zlength Z) (result_next)) = (i + 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result_next 0) )) ”
  &&  (IntArray.seg out 0 (i + 1 ) result_next )
  **  (IntArray.seg_shape out (i + 1 ) m )
).

Definition solver_entail_wit_11 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (result_next: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes prefix )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (((@Zlength Z) (result_next)) = (i + 1 ))) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result_next 0) ))),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.seg out 0 (i + 1 ) result_next )
  **  (IntArray.seg_shape out (i + 1 ) m )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  EX (prefix_2: (@list Z))  (result: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (PrefixSums pile_sizes prefix_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (((@Zlength Z) (result)) = (i + 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) )) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.seg out 0 (i + 1 ) result )
  **  (IntArray.seg_shape out (i + 1 ) m )
  **  (Int64Array.full pre (n + 1 ) prefix_2 )
.

Definition solver_return_wit_1 :=
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (result: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes prefix )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Z) (result)) = i)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.seg out 0 i result )
  **  (IntArray.seg_shape out i m )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  EX (result_2: (@list Z)) ,
  “ (Spec pile_sizes worm_queries result_2 ) ”
  &&  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full out m result_2 )
  **  (Int64Array.full_shape pre (n + 1 ) )
) \/
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (pre: Z) (prefix: (@list Z)) (result: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes prefix )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Z) (result)) = i)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (Spec pile_sizes worm_queries result ) ”
  &&  (Int64Array.full_shape pre (n + 1 ) )
).

Definition solver_return_wit_1_split_goal_1 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (pre: Z) (prefix: (@list Z)) (result: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes prefix )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Z) (result)) = i)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (Spec pile_sizes worm_queries result ) ”
.

Definition solver_return_wit_1_split_goal_spatial :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (n: Z) (m: Z) (pre: Z) (prefix: (@list Z)) (result: (@list Z)) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes prefix )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Z) (result)) = i)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (Int64Array.full pre (n + 1 ) prefix )
|--
  (Int64Array.full_shape pre (n + 1 ) )
.

Definition solver_partial_solve_wit_1 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix )),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.seg pre 0 (i + 1 ) prefix )
  **  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (prefix)) = (i + 1 )) ”
  &&  “ (PrefixSumsPrefix pile_sizes prefix ) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) prefix 0))
  **  (Int64Array.missing_i pre i 0 (i + 1 ) prefix )
  **  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> old_next)
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
.

Definition solver_partial_solve_wit_2 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix )),
  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (prefix) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (prefix)) = (i + 1 )) ”
  &&  “ (PrefixSumsPrefix pile_sizes prefix ) ”
  &&  (((piles + (i * sizeof(INT)))) # Int  |-> (Znth i pile_sizes 0))
  **  (IntArray.missing_i piles i 0 n pile_sizes )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (prefix) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
.

Definition solver_partial_solve_wit_3 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (old_next: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Z) (prefix)) = (i + 1 ))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix )),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.seg pre 0 ((i + 1 ) + 1 ) ((@app Z) (prefix) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (prefix)) = (i + 1 )) ”
  &&  “ (PrefixSumsPrefix pile_sizes prefix ) ”
  &&  (((pre + ((i + 1 ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i pre (i + 1 ) 0 ((i + 1 ) + 1 ) ((@app Z) (prefix) (((@cons Z) (old_next) ((@nil Z))))) )
  **  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full_shape out m )
  **  (Int64Array.missing_i_shape pre (i + 1 ) (i + 1 ) (n + 1 ) )
.

Definition solver_partial_solve_wit_4 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (result: (@list Z)) (old_out: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes prefix )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (((@Zlength Z) (result)) = i)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (IntArray.full piles n pile_sizes )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.seg out 0 i result )
  **  (((out + (i * sizeof(INT)))) # Int  |-> old_out)
  **  (IntArray.missing_i_shape out i i m )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (PrefixSums pile_sizes prefix ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (((@Zlength Z) (result)) = i) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) )) ”
  &&  (((queries + (i * sizeof(INT64)))) # Int64  |-> (Znth i worm_queries 0))
  **  (Int64Array.missing_i queries i 0 m worm_queries )
  **  (IntArray.full piles n pile_sizes )
  **  (IntArray.seg out 0 i result )
  **  (((out + (i * sizeof(INT)))) # Int  |-> old_out)
  **  (IntArray.missing_i_shape out i i m )
  **  (Int64Array.full pre (n + 1 ) prefix )
.

Definition solver_partial_solve_wit_5_pure :=
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (result: (@list Z)) (old_out: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes prefix )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (((@Zlength Z) (result)) = i)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (IntArray.seg out 0 (i + 1 ) ((@app Z) (result) (((@cons Z) (old_out) ((@nil Z))))) )
  **  (Int64Array.full queries m worm_queries )
  **  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full piles n pile_sizes )
  **  (IntArray.missing_i_shape out i i m )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ ((Znth i worm_queries 0) <= (Znth n prefix 0)) ”
  &&  “ (((@Zlength Z) (prefix)) = (n + 1 )) ”
) \/
(
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (result: (@list Z)) (old_out: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH13 : (Pre pile_sizes worm_queries )) (PreH14 : (n = ((@Zlength Z) (pile_sizes)))) (PreH15 : (m = ((@Zlength Z) (worm_queries)))) (PreH16 : (PrefixSums pile_sizes prefix )) (PreH17 : (0 <= i)) (PreH18 : (i < m)) (PreH19 : (((@Zlength Z) (result)) = i)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (IntArray.seg out 0 (i + 1 ) ((@app Z) (result) (((@cons Z) (old_out) ((@nil Z))))) )
  **  (Int64Array.full queries m worm_queries )
  **  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full piles n pile_sizes )
  **  (IntArray.missing_i_shape out i i m )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (((@Zlength Z) (prefix)) = (n + 1 )) ”
  &&  “ ((Znth i worm_queries 0) <= (Znth n prefix 0)) ”
).

Definition solver_partial_solve_wit_5_pure_split_goal_1 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (result: (@list Z)) (old_out: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH13 : (Pre pile_sizes worm_queries )) (PreH14 : (n = ((@Zlength Z) (pile_sizes)))) (PreH15 : (m = ((@Zlength Z) (worm_queries)))) (PreH16 : (PrefixSums pile_sizes prefix )) (PreH17 : (0 <= i)) (PreH18 : (i < m)) (PreH19 : (((@Zlength Z) (result)) = i)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (IntArray.seg out 0 (i + 1 ) ((@app Z) (result) (((@cons Z) (old_out) ((@nil Z))))) )
  **  (Int64Array.full queries m worm_queries )
  **  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full piles n pile_sizes )
  **  (IntArray.missing_i_shape out i i m )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (((@Zlength Z) (prefix)) = (n + 1 )) ”
.

Definition solver_partial_solve_wit_5_pure_split_goal_2 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (result: (@list Z)) (old_out: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH13 : (Pre pile_sizes worm_queries )) (PreH14 : (n = ((@Zlength Z) (pile_sizes)))) (PreH15 : (m = ((@Zlength Z) (worm_queries)))) (PreH16 : (PrefixSums pile_sizes prefix )) (PreH17 : (0 <= i)) (PreH18 : (i < m)) (PreH19 : (((@Zlength Z) (result)) = i)) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (IntArray.seg out 0 (i + 1 ) ((@app Z) (result) (((@cons Z) (old_out) ((@nil Z))))) )
  **  (Int64Array.full queries m worm_queries )
  **  ((( &( "piles" ) )) # Ptr  |-> piles)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "pre" ) )) # Ptr  |-> pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full piles n pile_sizes )
  **  (IntArray.missing_i_shape out i i m )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ ((Znth i worm_queries 0) <= (Znth n prefix 0)) ”
.

Definition solver_partial_solve_wit_5_aux :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (result: (@list Z)) (old_out: Z) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH7 : (Pre pile_sizes worm_queries )) (PreH8 : (n = ((@Zlength Z) (pile_sizes)))) (PreH9 : (m = ((@Zlength Z) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes prefix )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (((@Zlength Z) (result)) = i)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (IntArray.seg out 0 (i + 1 ) ((@app Z) (result) (((@cons Z) (old_out) ((@nil Z))))) )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full piles n pile_sizes )
  **  (IntArray.missing_i_shape out i i m )
  **  (Int64Array.full pre (n + 1 ) prefix )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (((@Zlength Z) (prefix)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ (1 <= (Znth i worm_queries 0)) ”
  &&  “ ((Znth i worm_queries 0) <= (Znth n prefix 0)) ”
  &&  “ (PrefixSums pile_sizes prefix ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (PrefixSums pile_sizes prefix ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (((@Zlength Z) (result)) = i) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) )) ”
  &&  (Int64Array.full pre (n + 1 ) prefix )
  **  (IntArray.seg out 0 (i + 1 ) ((@app Z) (result) (((@cons Z) (old_out) ((@nil Z))))) )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full piles n pile_sizes )
  **  (IntArray.missing_i_shape out i i m )
.

Definition solver_partial_solve_wit_5 := solver_partial_solve_wit_5_pure -> solver_partial_solve_wit_5_aux.

Definition solver_partial_solve_wit_6 :=
forall (pile_sizes: (@list Z)) (worm_queries: (@list Z)) (piles: Z) (n: Z) (queries: Z) (m: Z) (out: Z) (pre: Z) (prefix: (@list Z)) (result: (@list Z)) (old_out: Z) (i: Z) (retval: Z)  (PreH1 : (PileIndex pile_sizes (Znth i worm_queries 0) retval )) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0)))) (PreH8 : (Pre pile_sizes worm_queries )) (PreH9 : (n = ((@Zlength Z) (pile_sizes)))) (PreH10 : (m = ((@Zlength Z) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes prefix )) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (((@Zlength Z) (result)) = i)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) ))),
  (Int64Array.full pre (n + 1 ) prefix )
  **  (IntArray.seg out 0 (i + 1 ) ((@app Z) (result) (((@cons Z) (old_out) ((@nil Z))))) )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full piles n pile_sizes )
  **  (IntArray.missing_i_shape out i i m )
|--
  “ (PileIndex pile_sizes (Znth i worm_queries 0) retval ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k pile_sizes 0)) /\ ((Znth k pile_sizes 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (1 <= (Znth k worm_queries 0))) ”
  &&  “ (Pre pile_sizes worm_queries ) ”
  &&  “ (n = ((@Zlength Z) (pile_sizes))) ”
  &&  “ (m = ((@Zlength Z) (worm_queries))) ”
  &&  “ (PrefixSums pile_sizes prefix ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (((@Zlength Z) (result)) = i) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries 0) (Znth j result 0) )) ”
  &&  (((out + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i out i 0 (i + 1 ) ((@app Z) (result) (((@cons Z) (old_out) ((@nil Z))))) )
  **  (Int64Array.full pre (n + 1 ) prefix )
  **  (Int64Array.full queries m worm_queries )
  **  (IntArray.full piles n pile_sizes )
  **  (IntArray.missing_i_shape out i i m )
.

Module Type VC_Correct.


Axiom proof_of_locate_pile_safety_wit_1 : locate_pile_safety_wit_1.
Axiom proof_of_locate_pile_safety_wit_2 : locate_pile_safety_wit_2.
Axiom proof_of_locate_pile_safety_wit_3 : locate_pile_safety_wit_3.
Axiom proof_of_locate_pile_safety_wit_4 : locate_pile_safety_wit_4.
Axiom proof_of_locate_pile_safety_wit_5 : locate_pile_safety_wit_5.
Axiom proof_of_locate_pile_safety_wit_6 : locate_pile_safety_wit_6.
Axiom proof_of_locate_pile_safety_wit_7 : locate_pile_safety_wit_7.
Axiom proof_of_locate_pile_entail_wit_1 : locate_pile_entail_wit_1.
Axiom proof_of_locate_pile_entail_wit_2 : locate_pile_entail_wit_2.
Axiom proof_of_locate_pile_entail_wit_3_1 : locate_pile_entail_wit_3_1.
Axiom proof_of_locate_pile_entail_wit_3_2 : locate_pile_entail_wit_3_2.
Axiom proof_of_locate_pile_return_wit_1 : locate_pile_return_wit_1.
Axiom proof_of_locate_pile_partial_solve_wit_1 : locate_pile_partial_solve_wit_1.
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
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5_pure : solver_partial_solve_wit_5_pure.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.

End VC_Correct.
