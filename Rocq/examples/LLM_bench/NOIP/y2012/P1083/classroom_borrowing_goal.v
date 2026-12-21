From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1083 Require Import classroom_borrowing_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1083 Require Import classroom_borrowing_c_program_spec.
Import classroom_borrowing_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1083.classroom_borrowing_lib.
Local Open Scope sac_scope.

(*----- Function can_accept_orders -----*)

Definition can_accept_orders_safety_wit_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_accept_orders_safety_wit_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (((@Zlength Z) (diff)) = i)) (PreH12 : (ZeroPrefix diff i )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.seg difference 0 i diff )
  **  (Int64Array.undef_seg difference i (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_accept_orders_safety_wit_3 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (((@Zlength Z) (diff)) = i)) (PreH12 : (ZeroPrefix diff i )),
  (Int64Array.seg difference 0 (i + 1 ) ((@app Z) (diff) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg difference (i + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition can_accept_orders_safety_wit_4 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (((@Zlength Z) (diff)) = i)) (PreH12 : (ZeroPrefix diff i )),
  (Int64Array.seg difference 0 (i + 1 ) ((@app Z) (diff) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg difference (i + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_accept_orders_safety_wit_5 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (((@Zlength Z) (diff)) = i)) (PreH12 : (ZeroPrefix diff i )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.seg difference 0 i diff )
  **  (Int64Array.undef_seg difference i (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_accept_orders_safety_wit_6 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (Int64Array.full difference (n + 1 ) diff )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (((Znth s diff 0) + d ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth s diff 0) + d )) ”
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (Int64Array.full difference (n + 1 ) diff )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (((Znth s diff 0) + d ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth s diff 0) + d )) ”
).

Definition can_accept_orders_safety_wit_6_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (Int64Array.full difference (n + 1 ) diff )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (((Znth s diff 0) + d ) <= INT64_MAX) ”
.

Definition can_accept_orders_safety_wit_6_split_goal_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (Int64Array.full difference (n + 1 ) diff )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ ((INT64_MIN) <= ((Znth s diff 0) + d )) ”
.

Definition can_accept_orders_safety_wit_7 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (Int64Array.full difference (n + 1 ) ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (((Znth t ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) 0) - d ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth t ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) 0) - d )) ”
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (Int64Array.full difference (n + 1 ) ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (((Znth t ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) 0) - d ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth t ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) 0) - d )) ”
).

Definition can_accept_orders_safety_wit_7_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (Int64Array.full difference (n + 1 ) ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (((Znth t ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) 0) - d ) <= INT64_MAX) ”
.

Definition can_accept_orders_safety_wit_7_split_goal_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (Int64Array.full difference (n + 1 ) ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ ((INT64_MIN) <= ((Znth t ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) 0) - d )) ”
.

Definition can_accept_orders_safety_wit_8 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (Int64Array.full difference (n + 1 ) ((@replace_Znth Z) (t) (((Znth t ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) 0) - d )) (((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition can_accept_orders_safety_wit_9 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (Int64Array.full difference (n + 1 ) ((@replace_Znth Z) (t) (((Znth t ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) 0) - d )) (((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_accept_orders_safety_wit_10 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k >= count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  ((( &( "current" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_accept_orders_safety_wit_11 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k >= count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  ((( &( "current" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_accept_orders_safety_wit_12 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = count)) (PreH12 : (0 <= current)) (PreH13 : (current <= 1000000000)) (PreH14 : ((i = 0) -> (current = 0))) (PreH15 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH16 : (DaysChecked rs ds ss es count i )) (PreH17 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH18 : (DifferenceBuilt ds ss es diff count n )),
  (Int64Array.full difference (n + 1 ) diff )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "current" ) )) # Int64  |-> current)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ ((current + (Znth i diff 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (current + (Znth i diff 0) )) ”
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = count)) (PreH12 : (0 <= current)) (PreH13 : (current <= 1000000000)) (PreH14 : ((i = 0) -> (current = 0))) (PreH15 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH16 : (DaysChecked rs ds ss es count i )) (PreH17 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH18 : (DifferenceBuilt ds ss es diff count n )),
  (Int64Array.full difference (n + 1 ) diff )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "current" ) )) # Int64  |-> current)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ ((current + (Znth i diff 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (current + (Znth i diff 0) )) ”
).

Definition can_accept_orders_safety_wit_12_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = count)) (PreH12 : (0 <= current)) (PreH13 : (current <= 1000000000)) (PreH14 : ((i = 0) -> (current = 0))) (PreH15 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH16 : (DaysChecked rs ds ss es count i )) (PreH17 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH18 : (DifferenceBuilt ds ss es diff count n )),
  (Int64Array.full difference (n + 1 ) diff )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "current" ) )) # Int64  |-> current)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ ((current + (Znth i diff 0) ) <= INT64_MAX) ”
.

Definition can_accept_orders_safety_wit_12_split_goal_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = count)) (PreH12 : (0 <= current)) (PreH13 : (current <= 1000000000)) (PreH14 : ((i = 0) -> (current = 0))) (PreH15 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH16 : (DaysChecked rs ds ss es count i )) (PreH17 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH18 : (DifferenceBuilt ds ss es diff count n )),
  (Int64Array.full difference (n + 1 ) diff )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "current" ) )) # Int64  |-> current)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ ((INT64_MIN) <= (current + (Znth i diff 0) )) ”
.

Definition can_accept_orders_safety_wit_13 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : ((current + (Znth i diff 0) ) > (Znth i rs 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (0 <= count)) (PreH8 : (count <= m)) (PreH9 : (Pre n m rs ds ss es )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (k = count)) (PreH13 : (0 <= current)) (PreH14 : (current <= 1000000000)) (PreH15 : ((i = 0) -> (current = 0))) (PreH16 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH17 : (DaysChecked rs ds ss es count i )) (PreH18 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH19 : (DifferenceBuilt ds ss es diff count n )),
  (IntArray.full rooms n rs )
  **  (Int64Array.full difference (n + 1 ) diff )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "current" ) )) # Int64  |-> (current + (Znth i diff 0) ))
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_accept_orders_safety_wit_14 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : ((current + (Znth i diff 0) ) <= (Znth i rs 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (0 <= count)) (PreH8 : (count <= m)) (PreH9 : (Pre n m rs ds ss es )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (k = count)) (PreH13 : (0 <= current)) (PreH14 : (current <= 1000000000)) (PreH15 : ((i = 0) -> (current = 0))) (PreH16 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH17 : (DaysChecked rs ds ss es count i )) (PreH18 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH19 : (DifferenceBuilt ds ss es diff count n )),
  (IntArray.full rooms n rs )
  **  (Int64Array.full difference (n + 1 ) diff )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "current" ) )) # Int64  |-> (current + (Znth i diff 0) ))
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition can_accept_orders_safety_wit_15 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : ((current + (Znth i diff 0) ) <= (Znth i rs 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (0 <= count)) (PreH8 : (count <= m)) (PreH9 : (Pre n m rs ds ss es )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (k = count)) (PreH13 : (0 <= current)) (PreH14 : (current <= 1000000000)) (PreH15 : ((i = 0) -> (current = 0))) (PreH16 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH17 : (DaysChecked rs ds ss es count i )) (PreH18 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH19 : (DifferenceBuilt ds ss es diff count n )),
  (IntArray.full rooms n rs )
  **  (Int64Array.full difference (n + 1 ) diff )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "current" ) )) # Int64  |-> (current + (Znth i diff 0) ))
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_accept_orders_safety_wit_16 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = count)) (PreH12 : (0 <= current)) (PreH13 : (current <= 1000000000)) (PreH14 : ((i = 0) -> (current = 0))) (PreH15 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH16 : (DaysChecked rs ds ss es count i )) (PreH17 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH18 : (DifferenceBuilt ds ss es diff count n )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "current" ) )) # Int64  |-> current)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_accept_orders_entail_wit_1 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  EX (diff: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (diff)) = 0) ”
  &&  “ (ZeroPrefix diff 0 ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.seg difference 0 0 diff )
  **  (Int64Array.undef_seg difference 0 (n + 1 ) )
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )),
  TT && emp 
|--
  “ (ZeroPrefix (@nil Z) 0 ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition can_accept_orders_entail_wit_1_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )),
  (ZeroPrefix (@nil Z) 0 )
.

Definition can_accept_orders_entail_wit_1_split_goal_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition can_accept_orders_entail_wit_2 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (((@Zlength Z) (diff)) = i)) (PreH12 : (ZeroPrefix diff i )),
  (Int64Array.seg difference 0 (i + 1 ) ((@app Z) (diff) (((@cons Z) (0) ((@nil Z))))) )
  **  (Int64Array.undef_seg difference (i + 1 ) (n + 1 ) )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  EX (diff_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (diff_2)) = (i + 1 )) ”
  &&  “ (ZeroPrefix diff_2 (i + 1 ) ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.seg difference 0 (i + 1 ) diff_2 )
  **  (Int64Array.undef_seg difference (i + 1 ) (n + 1 ) )
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (((@Zlength Z) (diff)) = i)) (PreH12 : (ZeroPrefix diff i )),
  TT && emp 
|--
  “ (ZeroPrefix ((@app Z) (diff) (((@cons Z) (0) ((@nil Z))))) (i + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (diff) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition can_accept_orders_entail_wit_2_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (((@Zlength Z) (diff)) = i)) (PreH12 : (ZeroPrefix diff i )),
  (ZeroPrefix ((@app Z) (diff) (((@cons Z) (0) ((@nil Z))))) (i + 1 ) )
.

Definition can_accept_orders_entail_wit_2_split_goal_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (((@Zlength Z) (diff)) = i)) (PreH12 : (ZeroPrefix diff i )),
  (((@Zlength Z) (((@app Z) (diff) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 ))
.

Definition can_accept_orders_entail_wit_3 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (((@Zlength Z) (diff)) = i)) (PreH12 : (ZeroPrefix diff i )),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.seg difference 0 i diff )
  **  (Int64Array.undef_seg difference i (n + 1 ) )
|--
  EX (diff_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ (((@Zlength Z) (diff_2)) = (n + 1 )) ”
  &&  “ (DifferenceBuilt ds ss es diff_2 0 n ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff_2 )
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (((@Zlength Z) (diff)) = i)) (PreH12 : (ZeroPrefix diff i )),
  TT && emp 
|--
  “ (DifferenceBuilt ds ss es diff 0 n ) ”
  &&  emp
).

Definition can_accept_orders_entail_wit_3_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (((@Zlength Z) (diff)) = i)) (PreH12 : (ZeroPrefix diff i )),
  (DifferenceBuilt ds ss es diff 0 n )
.

Definition can_accept_orders_entail_wit_4 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k < count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  (IntArray.full end_ m es )
  **  (IntArray.full start m ss )
  **  (IntArray.full demand m ds )
  **  (IntArray.full rooms n rs )
  **  (Int64Array.full difference (n + 1 ) diff )
|--
  EX (diff_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < count) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ ((Znth k ds 0) = ((@Znth Z) (k) (ds) (0))) ”
  &&  “ ((Znth k ss 0) = ((@Znth Z) (k) (ss) (0))) ”
  &&  “ ((Znth k es 0) = ((@Znth Z) (k) (es) (0))) ”
  &&  “ (0 <= (Znth k ds 0)) ”
  &&  “ ((Znth k ds 0) <= 1000000000) ”
  &&  “ (0 <= (Znth k ss 0)) ”
  &&  “ ((Znth k ss 0) < (Znth k es 0)) ”
  &&  “ ((Znth k es 0) <= n) ”
  &&  “ (((@Zlength Z) (diff_2)) = (n + 1 )) ”
  &&  “ (DifferenceBuilt ds ss es diff_2 k n ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff_2 )
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k < count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  TT && emp 
|--
  “ ((Znth k es 0) <= n) ”
  &&  “ ((Znth k ss 0) < (Znth k es 0)) ”
  &&  “ (0 <= (Znth k ss 0)) ”
  &&  “ ((Znth k ds 0) <= 1000000000) ”
  &&  “ (0 <= (Znth k ds 0)) ”
  &&  emp
).

Definition can_accept_orders_entail_wit_4_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k < count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  ((Znth k es 0) <= n)
.

Definition can_accept_orders_entail_wit_4_split_goal_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k < count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  ((Znth k ss 0) < (Znth k es 0))
.

Definition can_accept_orders_entail_wit_4_split_goal_3 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k < count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  (0 <= (Znth k ss 0))
.

Definition can_accept_orders_entail_wit_4_split_goal_4 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k < count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  ((Znth k ds 0) <= 1000000000)
.

Definition can_accept_orders_entail_wit_4_split_goal_5 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k < count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  (0 <= (Znth k ds 0))
.

Definition can_accept_orders_entail_wit_5 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (Int64Array.full difference (n + 1 ) ((@replace_Znth Z) (t) (((Znth t ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) 0) - d )) (((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)))) )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  EX (diff_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= count) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ (((@Zlength Z) (diff_2)) = (n + 1 )) ”
  &&  “ (DifferenceBuilt ds ss es diff_2 (k + 1 ) n ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff_2 )
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  TT && emp 
|--
  “ (DifferenceBuilt ds ss es ((@replace_Znth Z) (t) (((Znth t ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) 0) - d )) (((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)))) (k + 1 ) n ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (t) (((Znth t ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) 0) - d )) (((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)))))) = (n + 1 )) ”
  &&  emp
).

Definition can_accept_orders_entail_wit_5_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (DifferenceBuilt ds ss es ((@replace_Znth Z) (t) (((Znth t ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) 0) - d )) (((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)))) (k + 1 ) n )
.

Definition can_accept_orders_entail_wit_5_split_goal_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (((@Zlength Z) (((@replace_Znth Z) (t) (((Znth t ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) 0) - d )) (((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)))))) = (n + 1 ))
.

Definition can_accept_orders_entail_wit_6 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k >= count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff )
|--
  EX (diff_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (k = count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ ((0 = 0) -> (0 = 0)) ”
  &&  “ ((0 > 0) -> (0 = (ClassroomDemand (ds) (ss) (es) (count) ((0 - 1 ))))) ”
  &&  “ (DaysChecked rs ds ss es count 0 ) ”
  &&  “ (((@Zlength Z) (diff_2)) = (n + 1 )) ”
  &&  “ (DifferenceBuilt ds ss es diff_2 count n ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff_2 )
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k >= count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  TT && emp 
|--
  “ (DifferenceBuilt ds ss es diff count n ) ”
  &&  “ (DaysChecked rs ds ss es count 0 ) ”
  &&  emp
).

Definition can_accept_orders_entail_wit_6_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k >= count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  (DifferenceBuilt ds ss es diff count n )
.

Definition can_accept_orders_entail_wit_6_split_goal_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k >= count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  (DaysChecked rs ds ss es count 0 )
.

Definition can_accept_orders_entail_wit_7 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : ((current + (Znth i diff 0) ) <= (Znth i rs 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (0 <= count)) (PreH8 : (count <= m)) (PreH9 : (Pre n m rs ds ss es )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (k = count)) (PreH13 : (0 <= current)) (PreH14 : (current <= 1000000000)) (PreH15 : ((i = 0) -> (current = 0))) (PreH16 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH17 : (DaysChecked rs ds ss es count i )) (PreH18 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH19 : (DifferenceBuilt ds ss es diff count n )),
  (IntArray.full rooms n rs )
  **  (Int64Array.full difference (n + 1 ) diff )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  EX (diff_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (k = count) ”
  &&  “ (0 <= (current + (Znth i diff 0) )) ”
  &&  “ ((current + (Znth i diff 0) ) <= 1000000000) ”
  &&  “ (((i + 1 ) = 0) -> ((current + (Znth i diff 0) ) = 0)) ”
  &&  “ (((i + 1 ) > 0) -> ((current + (Znth i diff 0) ) = (ClassroomDemand (ds) (ss) (es) (count) (((i + 1 ) - 1 ))))) ”
  &&  “ (DaysChecked rs ds ss es count (i + 1 ) ) ”
  &&  “ (((@Zlength Z) (diff_2)) = (n + 1 )) ”
  &&  “ (DifferenceBuilt ds ss es diff_2 count n ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff_2 )
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : ((current + (Znth i diff 0) ) <= (Znth i rs 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (0 <= count)) (PreH8 : (count <= m)) (PreH9 : (Pre n m rs ds ss es )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (k = count)) (PreH13 : (0 <= current)) (PreH14 : (current <= 1000000000)) (PreH15 : ((i = 0) -> (current = 0))) (PreH16 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH17 : (DaysChecked rs ds ss es count i )) (PreH18 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH19 : (DifferenceBuilt ds ss es diff count n )),
  TT && emp 
|--
  “ (DaysChecked rs ds ss es count (i + 1 ) ) ”
  &&  “ (((i + 1 ) > 0) -> ((current + (Znth i diff 0) ) = (ClassroomDemand (ds) (ss) (es) (count) (((i + 1 ) - 1 ))))) ”
  &&  “ ((current + (Znth i diff 0) ) <= 1000000000) ”
  &&  “ (0 <= (current + (Znth i diff 0) )) ”
  &&  emp
).

Definition can_accept_orders_entail_wit_7_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : ((current + (Znth i diff 0) ) <= (Znth i rs 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (0 <= count)) (PreH8 : (count <= m)) (PreH9 : (Pre n m rs ds ss es )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (k = count)) (PreH13 : (0 <= current)) (PreH14 : (current <= 1000000000)) (PreH15 : ((i = 0) -> (current = 0))) (PreH16 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH17 : (DaysChecked rs ds ss es count i )) (PreH18 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH19 : (DifferenceBuilt ds ss es diff count n )),
  (DaysChecked rs ds ss es count (i + 1 ) )
.

Definition can_accept_orders_entail_wit_7_split_goal_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : ((current + (Znth i diff 0) ) <= (Znth i rs 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (0 <= count)) (PreH8 : (count <= m)) (PreH9 : (Pre n m rs ds ss es )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (k = count)) (PreH13 : (0 <= current)) (PreH14 : (current <= 1000000000)) (PreH15 : ((i = 0) -> (current = 0))) (PreH16 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH17 : (DaysChecked rs ds ss es count i )) (PreH18 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH19 : (DifferenceBuilt ds ss es diff count n )),
  (((i + 1 ) > 0) -> ((current + (Znth i diff 0) ) = (ClassroomDemand (ds) (ss) (es) (count) (((i + 1 ) - 1 )))))
.

Definition can_accept_orders_entail_wit_7_split_goal_3 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : ((current + (Znth i diff 0) ) <= (Znth i rs 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (0 <= count)) (PreH8 : (count <= m)) (PreH9 : (Pre n m rs ds ss es )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (k = count)) (PreH13 : (0 <= current)) (PreH14 : (current <= 1000000000)) (PreH15 : ((i = 0) -> (current = 0))) (PreH16 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH17 : (DaysChecked rs ds ss es count i )) (PreH18 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH19 : (DifferenceBuilt ds ss es diff count n )),
  ((current + (Znth i diff 0) ) <= 1000000000)
.

Definition can_accept_orders_entail_wit_7_split_goal_4 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : ((current + (Znth i diff 0) ) <= (Znth i rs 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (0 <= count)) (PreH8 : (count <= m)) (PreH9 : (Pre n m rs ds ss es )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (k = count)) (PreH13 : (0 <= current)) (PreH14 : (current <= 1000000000)) (PreH15 : ((i = 0) -> (current = 0))) (PreH16 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH17 : (DaysChecked rs ds ss es count i )) (PreH18 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH19 : (DifferenceBuilt ds ss es diff count n )),
  (0 <= (current + (Znth i diff 0) ))
.

Definition can_accept_orders_return_wit_1 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = count)) (PreH12 : (0 <= current)) (PreH13 : (current <= 1000000000)) (PreH14 : ((i = 0) -> (current = 0))) (PreH15 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH16 : (DaysChecked rs ds ss es count i )) (PreH17 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH18 : (DifferenceBuilt ds ss es diff count n )),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff )
|--
  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((1 = 1) -> (OrdersFit rs ds ss es count )) ”
  &&  “ ((1 = 0) -> ~((OrdersFit rs ds ss es count ))) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = count)) (PreH12 : (0 <= current)) (PreH13 : (current <= 1000000000)) (PreH14 : ((i = 0) -> (current = 0))) (PreH15 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH16 : (DaysChecked rs ds ss es count i )) (PreH17 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH18 : (DifferenceBuilt ds ss es diff count n )),
  TT && emp 
|--
  “ ((1 = 1) -> (OrdersFit rs ds ss es count )) ”
  &&  emp
).

Definition can_accept_orders_return_wit_1_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = count)) (PreH12 : (0 <= current)) (PreH13 : (current <= 1000000000)) (PreH14 : ((i = 0) -> (current = 0))) (PreH15 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH16 : (DaysChecked rs ds ss es count i )) (PreH17 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH18 : (DifferenceBuilt ds ss es diff count n )),
  ((1 = 1) -> (OrdersFit rs ds ss es count ))
.

Definition can_accept_orders_return_wit_2 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : ((current + (Znth i diff 0) ) > (Znth i rs 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (0 <= count)) (PreH8 : (count <= m)) (PreH9 : (Pre n m rs ds ss es )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (k = count)) (PreH13 : (0 <= current)) (PreH14 : (current <= 1000000000)) (PreH15 : ((i = 0) -> (current = 0))) (PreH16 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH17 : (DaysChecked rs ds ss es count i )) (PreH18 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH19 : (DifferenceBuilt ds ss es diff count n )),
  (IntArray.full rooms n rs )
  **  (Int64Array.full difference (n + 1 ) diff )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 = 1) -> (OrdersFit rs ds ss es count )) ”
  &&  “ ((0 = 0) -> ~((OrdersFit rs ds ss es count ))) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : ((current + (Znth i diff 0) ) > (Znth i rs 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (0 <= count)) (PreH8 : (count <= m)) (PreH9 : (Pre n m rs ds ss es )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (k = count)) (PreH13 : (0 <= current)) (PreH14 : (current <= 1000000000)) (PreH15 : ((i = 0) -> (current = 0))) (PreH16 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH17 : (DaysChecked rs ds ss es count i )) (PreH18 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH19 : (DifferenceBuilt ds ss es diff count n )),
  TT && emp 
|--
  “ ((0 = 0) -> ~((OrdersFit rs ds ss es count ))) ”
  &&  emp
).

Definition can_accept_orders_return_wit_2_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : ((current + (Znth i diff 0) ) > (Znth i rs 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000000)) (PreH7 : (0 <= count)) (PreH8 : (count <= m)) (PreH9 : (Pre n m rs ds ss es )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (k = count)) (PreH13 : (0 <= current)) (PreH14 : (current <= 1000000000)) (PreH15 : ((i = 0) -> (current = 0))) (PreH16 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH17 : (DaysChecked rs ds ss es count i )) (PreH18 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH19 : (DifferenceBuilt ds ss es diff count n )),
  ((0 = 0) -> ~((OrdersFit rs ds ss es count )))
.

Definition can_accept_orders_partial_solve_wit_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= (n + 1 ))) (PreH11 : (((@Zlength Z) (diff)) = i)) (PreH12 : (ZeroPrefix diff i )),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.seg difference 0 i diff )
  **  (Int64Array.undef_seg difference i (n + 1 ) )
|--
  “ (i <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (((@Zlength Z) (diff)) = i) ”
  &&  “ (ZeroPrefix diff i ) ”
  &&  (((difference + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg difference (i + 1 ) (n + 1 ) )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.seg difference 0 i diff )
.

Definition can_accept_orders_partial_solve_wit_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k < count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff )
|--
  “ (k < count) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= count) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ (((@Zlength Z) (diff)) = (n + 1 )) ”
  &&  “ (DifferenceBuilt ds ss es diff k n ) ”
  &&  (((demand + (k * sizeof(INT)))) # Int  |-> (Znth k ds 0))
  **  (IntArray.missing_i demand k 0 m ds )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff )
.

Definition can_accept_orders_partial_solve_wit_3 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k < count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  (IntArray.full demand m ds )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff )
|--
  “ (k < count) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= count) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ (((@Zlength Z) (diff)) = (n + 1 )) ”
  &&  “ (DifferenceBuilt ds ss es diff k n ) ”
  &&  (((start + (k * sizeof(INT)))) # Int  |-> (Znth k ss 0))
  **  (IntArray.missing_i start k 0 m ss )
  **  (IntArray.full demand m ds )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff )
.

Definition can_accept_orders_partial_solve_wit_4 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z)  (PreH1 : (k < count)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= k)) (PreH10 : (k <= count)) (PreH11 : (i = (n + 1 ))) (PreH12 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH13 : (DifferenceBuilt ds ss es diff k n )),
  (IntArray.full start m ss )
  **  (IntArray.full demand m ds )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff )
|--
  “ (k < count) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= count) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ (((@Zlength Z) (diff)) = (n + 1 )) ”
  &&  “ (DifferenceBuilt ds ss es diff k n ) ”
  &&  (((end_ + (k * sizeof(INT)))) # Int  |-> (Znth k es 0))
  **  (IntArray.missing_i end_ k 0 m es )
  **  (IntArray.full start m ss )
  **  (IntArray.full demand m ds )
  **  (IntArray.full rooms n rs )
  **  (Int64Array.full difference (n + 1 ) diff )
.

Definition can_accept_orders_partial_solve_wit_5 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < count) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ (d = ((@Znth Z) (k) (ds) (0))) ”
  &&  “ (s = ((@Znth Z) (k) (ss) (0))) ”
  &&  “ (t = ((@Znth Z) (k) (es) (0))) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 1000000000) ”
  &&  “ (0 <= s) ”
  &&  “ (s < t) ”
  &&  “ (t <= n) ”
  &&  “ (((@Zlength Z) (diff)) = (n + 1 )) ”
  &&  “ (DifferenceBuilt ds ss es diff k n ) ”
  &&  (((difference + (s * sizeof(INT64)))) # Int64  |-> (Znth s diff 0))
  **  (Int64Array.missing_i difference s 0 (n + 1 ) diff )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
.

Definition can_accept_orders_partial_solve_wit_6 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (Int64Array.full difference (n + 1 ) diff )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < count) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ (d = ((@Znth Z) (k) (ds) (0))) ”
  &&  “ (s = ((@Znth Z) (k) (ss) (0))) ”
  &&  “ (t = ((@Znth Z) (k) (es) (0))) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 1000000000) ”
  &&  “ (0 <= s) ”
  &&  “ (s < t) ”
  &&  “ (t <= n) ”
  &&  “ (((@Zlength Z) (diff)) = (n + 1 )) ”
  &&  “ (DifferenceBuilt ds ss es diff k n ) ”
  &&  (((difference + (s * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i difference s 0 (n + 1 ) diff )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
.

Definition can_accept_orders_partial_solve_wit_7 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (Int64Array.full difference (n + 1 ) ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < count) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ (d = ((@Znth Z) (k) (ds) (0))) ”
  &&  “ (s = ((@Znth Z) (k) (ss) (0))) ”
  &&  “ (t = ((@Znth Z) (k) (es) (0))) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 1000000000) ”
  &&  “ (0 <= s) ”
  &&  “ (s < t) ”
  &&  “ (t <= n) ”
  &&  “ (((@Zlength Z) (diff)) = (n + 1 )) ”
  &&  “ (DifferenceBuilt ds ss es diff k n ) ”
  &&  (((difference + (t * sizeof(INT64)))) # Int64  |-> (Znth t ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) 0))
  **  (Int64Array.missing_i difference t 0 (n + 1 ) ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
.

Definition can_accept_orders_partial_solve_wit_8 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (k: Z) (i: Z) (d: Z) (s: Z) (t: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (0 <= count)) (PreH6 : (count <= m)) (PreH7 : (Pre n m rs ds ss es )) (PreH8 : (0 <= k)) (PreH9 : (k < count)) (PreH10 : (i = (n + 1 ))) (PreH11 : (d = ((@Znth Z) (k) (ds) (0)))) (PreH12 : (s = ((@Znth Z) (k) (ss) (0)))) (PreH13 : (t = ((@Znth Z) (k) (es) (0)))) (PreH14 : (0 <= d)) (PreH15 : (d <= 1000000000)) (PreH16 : (0 <= s)) (PreH17 : (s < t)) (PreH18 : (t <= n)) (PreH19 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH20 : (DifferenceBuilt ds ss es diff k n )),
  (Int64Array.full difference (n + 1 ) ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < count) ”
  &&  “ (i = (n + 1 )) ”
  &&  “ (d = ((@Znth Z) (k) (ds) (0))) ”
  &&  “ (s = ((@Znth Z) (k) (ss) (0))) ”
  &&  “ (t = ((@Znth Z) (k) (es) (0))) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 1000000000) ”
  &&  “ (0 <= s) ”
  &&  “ (s < t) ”
  &&  “ (t <= n) ”
  &&  “ (((@Zlength Z) (diff)) = (n + 1 )) ”
  &&  “ (DifferenceBuilt ds ss es diff k n ) ”
  &&  (((difference + (t * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i difference t 0 (n + 1 ) ((@replace_Znth Z) (s) (((Znth s diff 0) + d )) (diff)) )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
.

Definition can_accept_orders_partial_solve_wit_9 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = count)) (PreH12 : (0 <= current)) (PreH13 : (current <= 1000000000)) (PreH14 : ((i = 0) -> (current = 0))) (PreH15 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH16 : (DaysChecked rs ds ss es count i )) (PreH17 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH18 : (DifferenceBuilt ds ss es diff count n )),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.full difference (n + 1 ) diff )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (k = count) ”
  &&  “ (0 <= current) ”
  &&  “ (current <= 1000000000) ”
  &&  “ ((i = 0) -> (current = 0)) ”
  &&  “ ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 ))))) ”
  &&  “ (DaysChecked rs ds ss es count i ) ”
  &&  “ (((@Zlength Z) (diff)) = (n + 1 )) ”
  &&  “ (DifferenceBuilt ds ss es diff count n ) ”
  &&  (((difference + (i * sizeof(INT64)))) # Int64  |-> (Znth i diff 0))
  **  (Int64Array.missing_i difference i 0 (n + 1 ) diff )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
.

Definition can_accept_orders_partial_solve_wit_10 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (count: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (diff: (@list Z)) (i: Z) (k: Z) (current: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (0 <= count)) (PreH7 : (count <= m)) (PreH8 : (Pre n m rs ds ss es )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (k = count)) (PreH12 : (0 <= current)) (PreH13 : (current <= 1000000000)) (PreH14 : ((i = 0) -> (current = 0))) (PreH15 : ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 )))))) (PreH16 : (DaysChecked rs ds ss es count i )) (PreH17 : (((@Zlength Z) (diff)) = (n + 1 ))) (PreH18 : (DifferenceBuilt ds ss es diff count n )),
  (Int64Array.full difference (n + 1 ) diff )
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (k = count) ”
  &&  “ (0 <= current) ”
  &&  “ (current <= 1000000000) ”
  &&  “ ((i = 0) -> (current = 0)) ”
  &&  “ ((i > 0) -> (current = (ClassroomDemand (ds) (ss) (es) (count) ((i - 1 ))))) ”
  &&  “ (DaysChecked rs ds ss es count i ) ”
  &&  “ (((@Zlength Z) (diff)) = (n + 1 )) ”
  &&  “ (DifferenceBuilt ds ss es diff count n ) ”
  &&  (((rooms + (i * sizeof(INT)))) # Int  |-> (Znth i rs 0))
  **  (IntArray.missing_i rooms i 0 n rs )
  **  (Int64Array.full difference (n + 1 ) diff )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
.

(*----- Function first_rejected_order -----*)

Definition first_rejected_order_safety_wit_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es m ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es m )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000000)) (PreH10 : (Pre n m rs ds ss es )) (PreH11 : (retval <> 0)),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition first_rejected_order_safety_wit_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es m ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es m )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000000)) (PreH10 : (Pre n m rs ds ss es )) (PreH11 : (retval = 0)),
  ((( &( "accepted" ) )) # Int  |->_)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition first_rejected_order_safety_wit_3 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : (0 <= accepted)) (PreH7 : (accepted < rejected)) (PreH8 : (rejected <= m)) (PreH9 : (OrdersFit rs ds ss es accepted )) (PreH10 : ~((OrdersFit rs ds ss es rejected ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "accepted" ) )) # Int  |-> accepted)
  **  ((( &( "rejected" ) )) # Int  |-> rejected)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ ((rejected - accepted ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rejected - accepted )) ”
.

Definition first_rejected_order_safety_wit_4 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : (0 <= accepted)) (PreH7 : (accepted < rejected)) (PreH8 : (rejected <= m)) (PreH9 : (OrdersFit rs ds ss es accepted )) (PreH10 : ~((OrdersFit rs ds ss es rejected ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "accepted" ) )) # Int  |-> accepted)
  **  ((( &( "rejected" ) )) # Int  |-> rejected)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition first_rejected_order_safety_wit_5 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : ((rejected - accepted ) > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (Pre n m rs ds ss es )) (PreH7 : (0 <= accepted)) (PreH8 : (accepted < rejected)) (PreH9 : (rejected <= m)) (PreH10 : (OrdersFit rs ds ss es accepted )) (PreH11 : ~((OrdersFit rs ds ss es rejected ))),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "accepted" ) )) # Int  |-> accepted)
  **  ((( &( "rejected" ) )) # Int  |-> rejected)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ ((accepted + ((rejected - accepted ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (accepted + ((rejected - accepted ) ÷ 2 ) )) ”
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : ((rejected - accepted ) > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (Pre n m rs ds ss es )) (PreH7 : (0 <= accepted)) (PreH8 : (accepted < rejected)) (PreH9 : (rejected <= m)) (PreH10 : (OrdersFit rs ds ss es accepted )) (PreH11 : ~((OrdersFit rs ds ss es rejected ))),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "accepted" ) )) # Int  |-> accepted)
  **  ((( &( "rejected" ) )) # Int  |-> rejected)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ ((accepted + ((rejected - accepted ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (accepted + ((rejected - accepted ) ÷ 2 ) )) ”
).

Definition first_rejected_order_safety_wit_5_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : ((rejected - accepted ) > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (Pre n m rs ds ss es )) (PreH7 : (0 <= accepted)) (PreH8 : (accepted < rejected)) (PreH9 : (rejected <= m)) (PreH10 : (OrdersFit rs ds ss es accepted )) (PreH11 : ~((OrdersFit rs ds ss es rejected ))),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "accepted" ) )) # Int  |-> accepted)
  **  ((( &( "rejected" ) )) # Int  |-> rejected)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ ((accepted + ((rejected - accepted ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition first_rejected_order_safety_wit_5_split_goal_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : ((rejected - accepted ) > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (Pre n m rs ds ss es )) (PreH7 : (0 <= accepted)) (PreH8 : (accepted < rejected)) (PreH9 : (rejected <= m)) (PreH10 : (OrdersFit rs ds ss es accepted )) (PreH11 : ~((OrdersFit rs ds ss es rejected ))),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "accepted" ) )) # Int  |-> accepted)
  **  ((( &( "rejected" ) )) # Int  |-> rejected)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ ((INT_MIN) <= (accepted + ((rejected - accepted ) ÷ 2 ) )) ”
.

Definition first_rejected_order_safety_wit_6 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : ((rejected - accepted ) > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (Pre n m rs ds ss es )) (PreH7 : (0 <= accepted)) (PreH8 : (accepted < rejected)) (PreH9 : (rejected <= m)) (PreH10 : (OrdersFit rs ds ss es accepted )) (PreH11 : ~((OrdersFit rs ds ss es rejected ))),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "accepted" ) )) # Int  |-> accepted)
  **  ((( &( "rejected" ) )) # Int  |-> rejected)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ (((rejected - accepted ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition first_rejected_order_safety_wit_7 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : ((rejected - accepted ) > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (Pre n m rs ds ss es )) (PreH7 : (0 <= accepted)) (PreH8 : (accepted < rejected)) (PreH9 : (rejected <= m)) (PreH10 : (OrdersFit rs ds ss es accepted )) (PreH11 : ~((OrdersFit rs ds ss es rejected ))),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "accepted" ) )) # Int  |-> accepted)
  **  ((( &( "rejected" ) )) # Int  |-> rejected)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ ((rejected - accepted ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rejected - accepted )) ”
.

Definition first_rejected_order_safety_wit_8 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : ((rejected - accepted ) > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (Pre n m rs ds ss es )) (PreH7 : (0 <= accepted)) (PreH8 : (accepted < rejected)) (PreH9 : (rejected <= m)) (PreH10 : (OrdersFit rs ds ss es accepted )) (PreH11 : ~((OrdersFit rs ds ss es rejected ))),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "accepted" ) )) # Int  |-> accepted)
  **  ((( &( "rejected" ) )) # Int  |-> rejected)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition first_rejected_order_entail_wit_1 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es m ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es m )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000000)) (PreH10 : (Pre n m rs ds ss es )) (PreH11 : (retval = 0)),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < m) ”
  &&  “ (m <= m) ”
  &&  “ (OrdersFit rs ds ss es 0 ) ”
  &&  “ ~((OrdersFit rs ds ss es m )) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es m ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es m )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000000)) (PreH10 : (Pre n m rs ds ss es )) (PreH11 : (retval = 0)),
  TT && emp 
|--
  “ (OrdersFit rs ds ss es 0 ) ”
  &&  emp
).

Definition first_rejected_order_entail_wit_1_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es m ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es m )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000000)) (PreH10 : (Pre n m rs ds ss es )) (PreH11 : (retval = 0)),
  (OrdersFit rs ds ss es 0 )
.

Definition first_rejected_order_entail_wit_2_1 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : ((rejected - accepted ) > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (Pre n m rs ds ss es )) (PreH12 : (0 <= accepted)) (PreH13 : (accepted < rejected)) (PreH14 : (rejected <= m)) (PreH15 : (OrdersFit rs ds ss es accepted )) (PreH16 : ~((OrdersFit rs ds ss es rejected ))) (PreH17 : (retval <> 0)),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= (accepted + ((rejected - accepted ) ÷ 2 ) )) ”
  &&  “ ((accepted + ((rejected - accepted ) ÷ 2 ) ) < rejected) ”
  &&  “ (rejected <= m) ”
  &&  “ (OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) ) ”
  &&  “ ~((OrdersFit rs ds ss es rejected )) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (accepted: Z) (rejected: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : ((rejected - accepted ) > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (Pre n m rs ds ss es )) (PreH12 : (0 <= accepted)) (PreH13 : (accepted < rejected)) (PreH14 : (rejected <= m)) (PreH15 : (OrdersFit rs ds ss es accepted )) (PreH16 : ~((OrdersFit rs ds ss es rejected ))) (PreH17 : (retval <> 0)),
  TT && emp 
|--
  “ ((accepted + ((rejected - accepted ) ÷ 2 ) ) < rejected) ”
  &&  “ (0 <= (accepted + ((rejected - accepted ) ÷ 2 ) )) ”
  &&  emp
).

Definition first_rejected_order_entail_wit_2_1_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (accepted: Z) (rejected: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : ((rejected - accepted ) > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (Pre n m rs ds ss es )) (PreH12 : (0 <= accepted)) (PreH13 : (accepted < rejected)) (PreH14 : (rejected <= m)) (PreH15 : (OrdersFit rs ds ss es accepted )) (PreH16 : ~((OrdersFit rs ds ss es rejected ))) (PreH17 : (retval <> 0)),
  ((accepted + ((rejected - accepted ) ÷ 2 ) ) < rejected)
.

Definition first_rejected_order_entail_wit_2_1_split_goal_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (accepted: Z) (rejected: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : ((rejected - accepted ) > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (Pre n m rs ds ss es )) (PreH12 : (0 <= accepted)) (PreH13 : (accepted < rejected)) (PreH14 : (rejected <= m)) (PreH15 : (OrdersFit rs ds ss es accepted )) (PreH16 : ~((OrdersFit rs ds ss es rejected ))) (PreH17 : (retval <> 0)),
  (0 <= (accepted + ((rejected - accepted ) ÷ 2 ) ))
.

Definition first_rejected_order_entail_wit_2_2 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : ((rejected - accepted ) > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (Pre n m rs ds ss es )) (PreH12 : (0 <= accepted)) (PreH13 : (accepted < rejected)) (PreH14 : (rejected <= m)) (PreH15 : (OrdersFit rs ds ss es accepted )) (PreH16 : ~((OrdersFit rs ds ss es rejected ))) (PreH17 : (retval = 0)),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= accepted) ”
  &&  “ (accepted < (accepted + ((rejected - accepted ) ÷ 2 ) )) ”
  &&  “ ((accepted + ((rejected - accepted ) ÷ 2 ) ) <= m) ”
  &&  “ (OrdersFit rs ds ss es accepted ) ”
  &&  “ ~((OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) )) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (accepted: Z) (rejected: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : ((rejected - accepted ) > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (Pre n m rs ds ss es )) (PreH12 : (0 <= accepted)) (PreH13 : (accepted < rejected)) (PreH14 : (rejected <= m)) (PreH15 : (OrdersFit rs ds ss es accepted )) (PreH16 : ~((OrdersFit rs ds ss es rejected ))) (PreH17 : (retval = 0)),
  TT && emp 
|--
  “ ((accepted + ((rejected - accepted ) ÷ 2 ) ) <= m) ”
  &&  “ (accepted < (accepted + ((rejected - accepted ) ÷ 2 ) )) ”
  &&  emp
).

Definition first_rejected_order_entail_wit_2_2_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (accepted: Z) (rejected: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : ((rejected - accepted ) > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (Pre n m rs ds ss es )) (PreH12 : (0 <= accepted)) (PreH13 : (accepted < rejected)) (PreH14 : (rejected <= m)) (PreH15 : (OrdersFit rs ds ss es accepted )) (PreH16 : ~((OrdersFit rs ds ss es rejected ))) (PreH17 : (retval = 0)),
  ((accepted + ((rejected - accepted ) ÷ 2 ) ) <= m)
.

Definition first_rejected_order_entail_wit_2_2_split_goal_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (accepted: Z) (rejected: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es (accepted + ((rejected - accepted ) ÷ 2 ) ) )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : ((rejected - accepted ) > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000)) (PreH11 : (Pre n m rs ds ss es )) (PreH12 : (0 <= accepted)) (PreH13 : (accepted < rejected)) (PreH14 : (rejected <= m)) (PreH15 : (OrdersFit rs ds ss es accepted )) (PreH16 : ~((OrdersFit rs ds ss es rejected ))) (PreH17 : (retval = 0)),
  (accepted < (accepted + ((rejected - accepted ) ÷ 2 ) ))
.

Definition first_rejected_order_return_wit_1 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : ((rejected - accepted ) <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (Pre n m rs ds ss es )) (PreH7 : (0 <= accepted)) (PreH8 : (accepted < rejected)) (PreH9 : (rejected <= m)) (PreH10 : (OrdersFit rs ds ss es accepted )) (PreH11 : ~((OrdersFit rs ds ss es rejected ))),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ (Spec rs ds ss es rejected ) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (accepted: Z) (rejected: Z)  (PreH1 : ((rejected - accepted ) <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (Pre n m rs ds ss es )) (PreH7 : (0 <= accepted)) (PreH8 : (accepted < rejected)) (PreH9 : (rejected <= m)) (PreH10 : (OrdersFit rs ds ss es accepted )) (PreH11 : ~((OrdersFit rs ds ss es rejected ))),
  TT && emp 
|--
  “ (Spec rs ds ss es rejected ) ”
  &&  emp
).

Definition first_rejected_order_return_wit_1_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (accepted: Z) (rejected: Z)  (PreH1 : ((rejected - accepted ) <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (Pre n m rs ds ss es )) (PreH7 : (0 <= accepted)) (PreH8 : (accepted < rejected)) (PreH9 : (rejected <= m)) (PreH10 : (OrdersFit rs ds ss es accepted )) (PreH11 : ~((OrdersFit rs ds ss es rejected ))),
  (Spec rs ds ss es rejected )
.

Definition first_rejected_order_return_wit_2 :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es m ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es m )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000000)) (PreH10 : (Pre n m rs ds ss es )) (PreH11 : (retval <> 0)),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ (Spec rs ds ss es 0 ) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es m ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es m )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000000)) (PreH10 : (Pre n m rs ds ss es )) (PreH11 : (retval <> 0)),
  TT && emp 
|--
  “ (Spec rs ds ss es 0 ) ”
  &&  emp
).

Definition first_rejected_order_return_wit_2_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (OrdersFit rs ds ss es m ))) (PreH4 : ((retval = 0) -> ~((OrdersFit rs ds ss es m )))) (PreH5 : (Pre n m rs ds ss es )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000000)) (PreH10 : (Pre n m rs ds ss es )) (PreH11 : (retval <> 0)),
  (Spec rs ds ss es 0 )
.

Definition first_rejected_order_partial_solve_wit_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000)) (PreH5 : (Pre n m rs ds ss es )),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
.

Definition first_rejected_order_partial_solve_wit_2_pure :=
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : ((rejected - accepted ) > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (Pre n m rs ds ss es )) (PreH7 : (0 <= accepted)) (PreH8 : (accepted < rejected)) (PreH9 : (rejected <= m)) (PreH10 : (OrdersFit rs ds ss es accepted )) (PreH11 : ~((OrdersFit rs ds ss es rejected ))),
  ((( &( "middle" ) )) # Int  |-> (accepted + ((rejected - accepted ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "accepted" ) )) # Int  |-> accepted)
  **  ((( &( "rejected" ) )) # Int  |-> rejected)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ ((accepted + ((rejected - accepted ) ÷ 2 ) ) <= m) ”
  &&  “ (0 <= (accepted + ((rejected - accepted ) ÷ 2 ) )) ”
) \/
(
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : (rejected <= INT_MAX)) (PreH2 : (accepted <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((accepted + ((rejected - accepted ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (rejected >= INT_MIN)) (PreH7 : (accepted >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((accepted + ((rejected - accepted ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : ((rejected - accepted ) > 1)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (Pre n m rs ds ss es )) (PreH17 : (0 <= accepted)) (PreH18 : (accepted < rejected)) (PreH19 : (rejected <= m)) (PreH20 : (OrdersFit rs ds ss es accepted )) (PreH21 : ~((OrdersFit rs ds ss es rejected ))),
  ((( &( "middle" ) )) # Int  |-> (accepted + ((rejected - accepted ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "accepted" ) )) # Int  |-> accepted)
  **  ((( &( "rejected" ) )) # Int  |-> rejected)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ (0 <= (accepted + ((rejected - accepted ) ÷ 2 ) )) ”
  &&  “ ((accepted + ((rejected - accepted ) ÷ 2 ) ) <= m) ”
).

Definition first_rejected_order_partial_solve_wit_2_pure_split_goal_1 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : (rejected <= INT_MAX)) (PreH2 : (accepted <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((accepted + ((rejected - accepted ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (rejected >= INT_MIN)) (PreH7 : (accepted >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((accepted + ((rejected - accepted ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : ((rejected - accepted ) > 1)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (Pre n m rs ds ss es )) (PreH17 : (0 <= accepted)) (PreH18 : (accepted < rejected)) (PreH19 : (rejected <= m)) (PreH20 : (OrdersFit rs ds ss es accepted )) (PreH21 : ~((OrdersFit rs ds ss es rejected ))),
  ((( &( "middle" ) )) # Int  |-> (accepted + ((rejected - accepted ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "accepted" ) )) # Int  |-> accepted)
  **  ((( &( "rejected" ) )) # Int  |-> rejected)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ (0 <= (accepted + ((rejected - accepted ) ÷ 2 ) )) ”
.

Definition first_rejected_order_partial_solve_wit_2_pure_split_goal_2 :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : (rejected <= INT_MAX)) (PreH2 : (accepted <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((accepted + ((rejected - accepted ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (rejected >= INT_MIN)) (PreH7 : (accepted >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((accepted + ((rejected - accepted ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : ((rejected - accepted ) > 1)) (PreH12 : (1 <= n)) (PreH13 : (n <= 1000000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 1000000)) (PreH16 : (Pre n m rs ds ss es )) (PreH17 : (0 <= accepted)) (PreH18 : (accepted < rejected)) (PreH19 : (rejected <= m)) (PreH20 : (OrdersFit rs ds ss es accepted )) (PreH21 : ~((OrdersFit rs ds ss es rejected ))),
  ((( &( "middle" ) )) # Int  |-> (accepted + ((rejected - accepted ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rooms" ) )) # Ptr  |-> rooms)
  **  ((( &( "demand" ) )) # Ptr  |-> demand)
  **  ((( &( "start" ) )) # Ptr  |-> start)
  **  ((( &( "end" ) )) # Ptr  |-> end_)
  **  ((( &( "difference" ) )) # Ptr  |-> difference)
  **  ((( &( "accepted" ) )) # Int  |-> accepted)
  **  ((( &( "rejected" ) )) # Int  |-> rejected)
  **  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ ((accepted + ((rejected - accepted ) ÷ 2 ) ) <= m) ”
.

Definition first_rejected_order_partial_solve_wit_2_aux :=
forall (rs: (@list Z)) (ds: (@list Z)) (ss: (@list Z)) (es: (@list Z)) (n: Z) (m: Z) (rooms: Z) (demand: Z) (start: Z) (end_: Z) (difference: Z) (accepted: Z) (rejected: Z)  (PreH1 : ((rejected - accepted ) > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000)) (PreH6 : (Pre n m rs ds ss es )) (PreH7 : (0 <= accepted)) (PreH8 : (accepted < rejected)) (PreH9 : (rejected <= m)) (PreH10 : (OrdersFit rs ds ss es accepted )) (PreH11 : ~((OrdersFit rs ds ss es rejected ))),
  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= (accepted + ((rejected - accepted ) ÷ 2 ) )) ”
  &&  “ ((accepted + ((rejected - accepted ) ÷ 2 ) ) <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ ((rejected - accepted ) > 1) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  “ (0 <= accepted) ”
  &&  “ (accepted < rejected) ”
  &&  “ (rejected <= m) ”
  &&  “ (OrdersFit rs ds ss es accepted ) ”
  &&  “ ~((OrdersFit rs ds ss es rejected )) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )
.

Definition first_rejected_order_partial_solve_wit_2 := first_rejected_order_partial_solve_wit_2_pure -> first_rejected_order_partial_solve_wit_2_aux.

Module Type VC_Correct.


Axiom proof_of_can_accept_orders_safety_wit_1 : can_accept_orders_safety_wit_1.
Axiom proof_of_can_accept_orders_safety_wit_2 : can_accept_orders_safety_wit_2.
Axiom proof_of_can_accept_orders_safety_wit_3 : can_accept_orders_safety_wit_3.
Axiom proof_of_can_accept_orders_safety_wit_4 : can_accept_orders_safety_wit_4.
Axiom proof_of_can_accept_orders_safety_wit_5 : can_accept_orders_safety_wit_5.
Axiom proof_of_can_accept_orders_safety_wit_6 : can_accept_orders_safety_wit_6.
Axiom proof_of_can_accept_orders_safety_wit_7 : can_accept_orders_safety_wit_7.
Axiom proof_of_can_accept_orders_safety_wit_8 : can_accept_orders_safety_wit_8.
Axiom proof_of_can_accept_orders_safety_wit_9 : can_accept_orders_safety_wit_9.
Axiom proof_of_can_accept_orders_safety_wit_10 : can_accept_orders_safety_wit_10.
Axiom proof_of_can_accept_orders_safety_wit_11 : can_accept_orders_safety_wit_11.
Axiom proof_of_can_accept_orders_safety_wit_12 : can_accept_orders_safety_wit_12.
Axiom proof_of_can_accept_orders_safety_wit_13 : can_accept_orders_safety_wit_13.
Axiom proof_of_can_accept_orders_safety_wit_14 : can_accept_orders_safety_wit_14.
Axiom proof_of_can_accept_orders_safety_wit_15 : can_accept_orders_safety_wit_15.
Axiom proof_of_can_accept_orders_safety_wit_16 : can_accept_orders_safety_wit_16.
Axiom proof_of_can_accept_orders_entail_wit_1 : can_accept_orders_entail_wit_1.
Axiom proof_of_can_accept_orders_entail_wit_2 : can_accept_orders_entail_wit_2.
Axiom proof_of_can_accept_orders_entail_wit_3 : can_accept_orders_entail_wit_3.
Axiom proof_of_can_accept_orders_entail_wit_4 : can_accept_orders_entail_wit_4.
Axiom proof_of_can_accept_orders_entail_wit_5 : can_accept_orders_entail_wit_5.
Axiom proof_of_can_accept_orders_entail_wit_6 : can_accept_orders_entail_wit_6.
Axiom proof_of_can_accept_orders_entail_wit_7 : can_accept_orders_entail_wit_7.
Axiom proof_of_can_accept_orders_return_wit_1 : can_accept_orders_return_wit_1.
Axiom proof_of_can_accept_orders_return_wit_2 : can_accept_orders_return_wit_2.
Axiom proof_of_can_accept_orders_partial_solve_wit_1 : can_accept_orders_partial_solve_wit_1.
Axiom proof_of_can_accept_orders_partial_solve_wit_2 : can_accept_orders_partial_solve_wit_2.
Axiom proof_of_can_accept_orders_partial_solve_wit_3 : can_accept_orders_partial_solve_wit_3.
Axiom proof_of_can_accept_orders_partial_solve_wit_4 : can_accept_orders_partial_solve_wit_4.
Axiom proof_of_can_accept_orders_partial_solve_wit_5 : can_accept_orders_partial_solve_wit_5.
Axiom proof_of_can_accept_orders_partial_solve_wit_6 : can_accept_orders_partial_solve_wit_6.
Axiom proof_of_can_accept_orders_partial_solve_wit_7 : can_accept_orders_partial_solve_wit_7.
Axiom proof_of_can_accept_orders_partial_solve_wit_8 : can_accept_orders_partial_solve_wit_8.
Axiom proof_of_can_accept_orders_partial_solve_wit_9 : can_accept_orders_partial_solve_wit_9.
Axiom proof_of_can_accept_orders_partial_solve_wit_10 : can_accept_orders_partial_solve_wit_10.
Axiom proof_of_first_rejected_order_safety_wit_1 : first_rejected_order_safety_wit_1.
Axiom proof_of_first_rejected_order_safety_wit_2 : first_rejected_order_safety_wit_2.
Axiom proof_of_first_rejected_order_safety_wit_3 : first_rejected_order_safety_wit_3.
Axiom proof_of_first_rejected_order_safety_wit_4 : first_rejected_order_safety_wit_4.
Axiom proof_of_first_rejected_order_safety_wit_5 : first_rejected_order_safety_wit_5.
Axiom proof_of_first_rejected_order_safety_wit_6 : first_rejected_order_safety_wit_6.
Axiom proof_of_first_rejected_order_safety_wit_7 : first_rejected_order_safety_wit_7.
Axiom proof_of_first_rejected_order_safety_wit_8 : first_rejected_order_safety_wit_8.
Axiom proof_of_first_rejected_order_entail_wit_1 : first_rejected_order_entail_wit_1.
Axiom proof_of_first_rejected_order_entail_wit_2_1 : first_rejected_order_entail_wit_2_1.
Axiom proof_of_first_rejected_order_entail_wit_2_2 : first_rejected_order_entail_wit_2_2.
Axiom proof_of_first_rejected_order_return_wit_1 : first_rejected_order_return_wit_1.
Axiom proof_of_first_rejected_order_return_wit_2 : first_rejected_order_return_wit_2.
Axiom proof_of_first_rejected_order_partial_solve_wit_1 : first_rejected_order_partial_solve_wit_1.
Axiom proof_of_first_rejected_order_partial_solve_wit_2_pure : first_rejected_order_partial_solve_wit_2_pure.
Axiom proof_of_first_rejected_order_partial_solve_wit_2 : first_rejected_order_partial_solve_wit_2.

End VC_Correct.
