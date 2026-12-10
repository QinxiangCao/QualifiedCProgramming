From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import AUXLib.MonotonicList.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (powers: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as p), ((_ as n), (_ as d))) =>
  (“ (1 <= d) ”
  &&  “ (d <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i powers 0)) /\ ((Znth i powers 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (powers))) ”
  &&  (IntArray.full p n powers )))
  (fun '((_ as p), ((_ as n), (_ as d))) retval =>
  (EX (p_after: (@list Z)) ,
  “ (Spec d powers retval ) ”
  &&  “ (Permutation powers p_after ) ”
  &&  (IntArray.full p n p_after )))
  F.
End solver.
Module quicksort_desc.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (mono_noninc l1 ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End quicksort_desc.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module quicksort_desc.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_desc" ) ) Specs.quicksort_desc.default.
End quicksort_desc.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (l1: (@list Z))  (PreH1 : (Permutation powers l1 )) (PreH2 : (mono_noninc l1 )) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i powers 0)) /\ ((Znth i powers 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (powers)))),
  ((( &( "wins" ) )) # Int  |->_)
  **  (IntArray.full p n l1 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (l1: (@list Z))  (PreH1 : (Permutation powers l1 )) (PreH2 : (mono_noninc l1 )) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i powers 0)) /\ ((Znth i powers 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (powers)))),
  ((( &( "used" ) )) # Int64  |->_)
  **  ((( &( "wins" ) )) # Int  |-> 0)
  **  (IntArray.full p n l1 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (l1: (@list Z))  (PreH1 : (Permutation powers l1 )) (PreH2 : (mono_noninc l1 )) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i powers 0)) /\ ((Znth i powers 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (powers)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "used" ) )) # Int64  |-> 0)
  **  ((( &( "wins" ) )) # Int  |-> 0)
  **  (IntArray.full p n l1 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
(
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH8 : (Permutation powers sorted )) (PreH9 : (mono_noninc sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : (0 <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "need" ) )) # Int64  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> wins)
  **  ((( &( "used" ) )) # Int64  |-> used)
|--
  “ (((d ÷ (Znth i sorted 0) ) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((d ÷ (Znth i sorted 0) ) + 1 )) ”
) \/
(
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH8 : (Permutation powers sorted )) (PreH9 : (mono_noninc sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : (0 <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "need" ) )) # Int64  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> wins)
  **  ((( &( "used" ) )) # Int64  |-> used)
|--
  “ (((d ÷ (Znth i sorted 0) ) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((d ÷ (Znth i sorted 0) ) + 1 )) ”
).

Definition solver_safety_wit_4_split_goal_1 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH8 : (Permutation powers sorted )) (PreH9 : (mono_noninc sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : (0 <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "need" ) )) # Int64  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> wins)
  **  ((( &( "used" ) )) # Int64  |-> used)
|--
  “ (((d ÷ (Znth i sorted 0) ) + 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_4_split_goal_2 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH8 : (Permutation powers sorted )) (PreH9 : (mono_noninc sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : (0 <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "need" ) )) # Int64  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> wins)
  **  ((( &( "used" ) )) # Int64  |-> used)
|--
  “ ((INT64_MIN) <= ((d ÷ (Znth i sorted 0) ) + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH8 : (Permutation powers sorted )) (PreH9 : (mono_noninc sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : (0 <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "need" ) )) # Int64  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> wins)
  **  ((( &( "used" ) )) # Int64  |-> used)
|--
  “ ((d <> (INT64_MIN)) \/ ((Znth i sorted 0) <> (-1))) ”
  &&  “ ((Znth i sorted 0) <> 0) ”
.

Definition solver_safety_wit_6 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH8 : (Permutation powers sorted )) (PreH9 : (mono_noninc sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : (0 <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "need" ) )) # Int64  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> wins)
  **  ((( &( "used" ) )) # Int64  |-> used)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
(
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH8 : (Permutation powers sorted )) (PreH9 : (mono_noninc sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : (0 <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "need" ) )) # Int64  |-> ((d ÷ (Znth i sorted 0) ) + 1 ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> wins)
  **  ((( &( "used" ) )) # Int64  |-> used)
|--
  “ ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (used + ((d ÷ (Znth i sorted 0) ) + 1 ) )) ”
) \/
(
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH8 : (Permutation powers sorted )) (PreH9 : (mono_noninc sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : (0 <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "need" ) )) # Int64  |-> ((d ÷ (Znth i sorted 0) ) + 1 ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> wins)
  **  ((( &( "used" ) )) # Int64  |-> used)
|--
  “ ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (used + ((d ÷ (Znth i sorted 0) ) + 1 ) )) ”
).

Definition solver_safety_wit_7_split_goal_1 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH8 : (Permutation powers sorted )) (PreH9 : (mono_noninc sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : (0 <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "need" ) )) # Int64  |-> ((d ÷ (Znth i sorted 0) ) + 1 ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> wins)
  **  ((( &( "used" ) )) # Int64  |-> used)
|--
  “ ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_7_split_goal_2 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH8 : (Permutation powers sorted )) (PreH9 : (mono_noninc sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : (0 <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "need" ) )) # Int64  |-> ((d ÷ (Znth i sorted 0) ) + 1 ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> wins)
  **  ((( &( "used" ) )) # Int64  |-> used)
|--
  “ ((INT64_MIN) <= (used + ((d ÷ (Znth i sorted 0) ) + 1 ) )) ”
.

Definition solver_safety_wit_8 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH9 : (Permutation powers sorted )) (PreH10 : (mono_noninc sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : (0 <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "need" ) )) # Int64  |-> ((d ÷ (Znth i sorted 0) ) + 1 ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> wins)
  **  ((( &( "used" ) )) # Int64  |-> used)
|--
  “ ((wins + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (wins + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH9 : (Permutation powers sorted )) (PreH10 : (mono_noninc sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : (0 <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "need" ) )) # Int64  |-> ((d ÷ (Znth i sorted 0) ) + 1 ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> wins)
  **  ((( &( "used" ) )) # Int64  |-> used)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH9 : (Permutation powers sorted )) (PreH10 : (mono_noninc sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : (0 <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "need" ) )) # Int64  |-> ((d ÷ (Znth i sorted 0) ) + 1 ))
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> (wins + 1 ))
  **  ((( &( "used" ) )) # Int64  |-> used)
|--
  “ ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (used + ((d ÷ (Znth i sorted 0) ) + 1 ) )) ”
.

Definition solver_safety_wit_11 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH9 : (Permutation powers sorted )) (PreH10 : (mono_noninc sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : (0 <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> (wins + 1 ))
  **  ((( &( "used" ) )) # Int64  |-> (used + ((d ÷ (Znth i sorted 0) ) + 1 ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH9 : (Permutation powers sorted )) (PreH10 : (mono_noninc sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : (0 <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "wins" ) )) # Int  |-> (wins + 1 ))
  **  ((( &( "used" ) )) # Int64  |-> (used + ((d ÷ (Znth i sorted 0) ) + 1 ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (l1: (@list Z))  (PreH1 : (Permutation powers l1 )) (PreH2 : (mono_noninc l1 )) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i powers 0)) /\ ((Znth i powers 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (powers)))),
  (IntArray.full p n l1 )
|--
  EX (sorted: (@list Z)) ,
  “ (1 <= d) ”
  &&  “ (d <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (Permutation powers sorted ) ”
  &&  “ (mono_noninc sorted ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (BasketballGreedyPrefix sorted d 0 0 ) ”
  &&  (IntArray.full p n sorted )
) \/
(
forall (powers: (@list Z)) (n: Z) (d: Z) (l1: (@list Z))  (PreH1 : (Permutation powers l1 )) (PreH2 : (mono_noninc l1 )) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i powers 0)) /\ ((Znth i powers 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (powers)))),
  TT && emp 
|--
  “ (BasketballGreedyPrefix l1 d 0 0 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k l1 0)) /\ ((Znth k l1 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (powers: (@list Z)) (n: Z) (d: Z) (l1: (@list Z))  (PreH1 : (Permutation powers l1 )) (PreH2 : (mono_noninc l1 )) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i powers 0)) /\ ((Znth i powers 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (powers)))),
  (BasketballGreedyPrefix l1 d 0 0 )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (powers: (@list Z)) (n: Z) (d: Z) (l1: (@list Z))  (PreH1 : (Permutation powers l1 )) (PreH2 : (mono_noninc l1 )) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i powers 0)) /\ ((Znth i powers 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (powers)))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k l1 0)) /\ ((Znth k l1 0) <= 1000000000)))
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (powers: (@list Z)) (n: Z) (d: Z) (l1: (@list Z))  (PreH1 : (Permutation powers l1 )) (PreH2 : (mono_noninc l1 )) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i powers 0)) /\ ((Znth i powers 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (powers)))),
  (((@Zlength Z) (l1)) = n)
.

Definition solver_entail_wit_2 :=
(
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) > n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH9 : (Permutation powers sorted )) (PreH10 : (mono_noninc sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : (0 <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
|--
  EX (sorted_2: (@list Z)) ,
  “ (1 <= d) ”
  &&  “ (d <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted_2 0)) /\ ((Znth k sorted_2 0) <= 1000000000))) ”
  &&  “ (Permutation powers sorted_2 ) ”
  &&  “ (mono_noninc sorted_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (wins = i) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= n) ”
  &&  “ (((d ÷ (Znth i sorted 0) ) + 1 ) = ((d ÷ ((@Znth Z) (i) (sorted_2) (0)) ) + 1 )) ”
  &&  “ ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) > n) ”
  &&  “ (BasketballGreedyPrefix sorted_2 d i used ) ”
  &&  “ (Spec d powers wins ) ”
  &&  (IntArray.full p n sorted_2 )
) \/
(
forall (powers: (@list Z)) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) > n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH9 : (Permutation powers sorted )) (PreH10 : (mono_noninc sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : (0 <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used )),
  TT && emp 
|--
  “ (Spec d powers i ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (powers: (@list Z)) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) > n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH9 : (Permutation powers sorted )) (PreH10 : (mono_noninc sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : (0 <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used )),
  (Spec d powers i )
.

Definition solver_entail_wit_3 :=
(
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH9 : (Permutation powers sorted )) (PreH10 : (mono_noninc sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : (0 <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
|--
  EX (sorted_2: (@list Z)) ,
  “ (1 <= d) ”
  &&  “ (d <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted_2 0)) /\ ((Znth k sorted_2 0) <= 1000000000))) ”
  &&  “ (Permutation powers sorted_2 ) ”
  &&  “ (mono_noninc sorted_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((wins + 1 ) = (i + 1 )) ”
  &&  “ (0 <= (used + ((d ÷ (Znth i sorted 0) ) + 1 ) )) ”
  &&  “ ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) <= n) ”
  &&  “ (BasketballGreedyPrefix sorted_2 d (i + 1 ) (used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) ) ”
  &&  (IntArray.full p n sorted_2 )
) \/
(
forall (powers: (@list Z)) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH9 : (Permutation powers sorted )) (PreH10 : (mono_noninc sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : (0 <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used )),
  TT && emp 
|--
  “ (BasketballGreedyPrefix sorted d (i + 1 ) (used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) ) ”
  &&  “ (0 <= (used + ((d ÷ (Znth i sorted 0) ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (powers: (@list Z)) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH9 : (Permutation powers sorted )) (PreH10 : (mono_noninc sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : (0 <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used )),
  (BasketballGreedyPrefix sorted d (i + 1 ) (used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (powers: (@list Z)) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : ((used + ((d ÷ (Znth i sorted 0) ) + 1 ) ) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH9 : (Permutation powers sorted )) (PreH10 : (mono_noninc sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : (0 <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used )),
  (0 <= (used + ((d ÷ (Znth i sorted 0) ) + 1 ) ))
.

Definition solver_return_wit_1 :=
(
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH8 : (Permutation powers sorted )) (PreH9 : (mono_noninc sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : (0 <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
|--
  EX (p_after: (@list Z)) ,
  “ (Spec d powers wins ) ”
  &&  “ (Permutation powers p_after ) ”
  &&  (IntArray.full p n p_after )
) \/
(
forall (powers: (@list Z)) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH8 : (Permutation powers sorted )) (PreH9 : (mono_noninc sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : (0 <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used )),
  TT && emp 
|--
  “ (Spec d powers i ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (powers: (@list Z)) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH8 : (Permutation powers sorted )) (PreH9 : (mono_noninc sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : (0 <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used )),
  (Spec d powers i )
.

Definition solver_return_wit_2 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z) (need: Z)  (PreH1 : (1 <= d)) (PreH2 : (d <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH7 : (Permutation powers sorted )) (PreH8 : (mono_noninc sorted )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (wins = i)) (PreH12 : (0 <= used)) (PreH13 : (used <= n)) (PreH14 : (need = ((d ÷ ((@Znth Z) (i) (sorted) (0)) ) + 1 ))) (PreH15 : ((used + need ) > n)) (PreH16 : (BasketballGreedyPrefix sorted d i used )) (PreH17 : (Spec d powers wins )),
  (IntArray.full p n sorted )
|--
  EX (p_after: (@list Z)) ,
  “ (Spec d powers wins ) ”
  &&  “ (Permutation powers p_after ) ”
  &&  (IntArray.full p n p_after )
.

Definition solver_partial_solve_wit_1 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z)  (PreH1 : (1 <= d)) (PreH2 : (d <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i powers 0)) /\ ((Znth i powers 0) <= 1000000000)))) (PreH6 : (n = ((@Zlength Z) (powers)))),
  (IntArray.full p n powers )
|--
  “ (0 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i powers 0)) /\ ((Znth i powers 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (powers))) ”
  &&  (IntArray.full p n powers )
.

Definition solver_partial_solve_wit_2 :=
forall (powers: (@list Z)) (p: Z) (n: Z) (d: Z) (sorted: (@list Z)) (i: Z) (wins: Z) (used: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000)))) (PreH8 : (Permutation powers sorted )) (PreH9 : (mono_noninc sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : (0 <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used )),
  (IntArray.full p n sorted )
|--
  “ (i < n) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 1000000000))) ”
  &&  “ (Permutation powers sorted ) ”
  &&  “ (mono_noninc sorted ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (wins = i) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= n) ”
  &&  “ (BasketballGreedyPrefix sorted d i used ) ”
  &&  (((p + (i * sizeof(INT)))) # Int  |-> (Znth i sorted 0))
  **  (IntArray.missing_i p i 0 n sorted )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.

End VC_Correct.
