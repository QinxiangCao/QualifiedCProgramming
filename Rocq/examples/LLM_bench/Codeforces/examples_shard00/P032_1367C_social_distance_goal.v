From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32], i32)%ctype :=
  fun F =>
ALL (seats: (@list Z)),
HoareFun ([ * i8; i32; i32], i32)%ctype
  (fun '((_ as s), ((_ as n), (_ as k))) =>
  (“ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (seats))) ”
  &&  “ (((@Zlength Z) (seats)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (seats)))) -> (((Znth i seats 0) = 48) \/ ((Znth i seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as s), ((_ as n), (_ as k))) retval =>
  (“ (Spec k seats retval ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End solver.
Module free.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z))  (cap: Z) ,
  (IntArray.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End free.
Module malloc.
Definition malloc_int : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.undef_full retval cap )))
  F.
End malloc.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module free.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
End free.
Module malloc.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
End malloc.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (seats)))) (PreH4 : (((@Zlength Z) (seats)) <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (seats)))) -> (((Znth i seats 0) = 48) \/ ((Znth i seats 0) = 49)))) (PreH6 : (Pre k seats )),
  ((( &( "last" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (((-k) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((-k) - 1 )) ”
.

Definition solver_safety_wit_2 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (seats)))) (PreH4 : (((@Zlength Z) (seats)) <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (seats)))) -> (((Znth i seats 0) = 48) \/ ((Znth i seats 0) = 49)))) (PreH6 : (Pre k seats )),
  ((( &( "last" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (k <> (INT_MIN)) ”
.

Definition solver_safety_wit_3 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (seats)))) (PreH4 : (((@Zlength Z) (seats)) <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (seats)))) -> (((Znth i seats 0) = 48) \/ ((Znth i seats 0) = 49)))) (PreH6 : (Pre k seats )),
  ((( &( "last" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (seats)))) (PreH4 : (((@Zlength Z) (seats)) <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (seats)))) -> (((Znth i seats 0) = 48) \/ ((Znth i seats 0) = 49)))) (PreH6 : (Pre k seats )),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (seats)))) (PreH5 : (((@Zlength Z) (seats)) <= 200000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (seats)))) -> (((Znth i seats 0) = 48) \/ ((Znth i seats 0) = 49)))) (PreH7 : (Pre k seats )),
  ((( &( "nearest" ) )) # Int  |->_)
  **  (IntArray.undef_full retval n )
  **  ((( &( "next" ) )) # Ptr  |-> retval)
  **  ((( &( "last" ) )) # Int  |-> ((-k) - 1 ))
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((n + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + k )) ”
.

Definition solver_safety_wit_6 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (seats)))) (PreH5 : (((@Zlength Z) (seats)) <= 200000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (seats)))) -> (((Znth i seats 0) = 48) \/ ((Znth i seats 0) = 49)))) (PreH7 : (Pre k seats )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "nearest" ) )) # Int  |-> (n + k ))
  **  (IntArray.undef_full retval n )
  **  ((( &( "next" ) )) # Ptr  |-> retval)
  **  ((( &( "last" ) )) # Int  |-> ((-k) - 1 ))
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (seats)))) (PreH5 : (((@Zlength Z) (seats)) <= 200000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (seats)))) -> (((Znth i seats 0) = 48) \/ ((Znth i seats 0) = 49)))) (PreH7 : (Pre k seats )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "nearest" ) )) # Int  |-> (n + k ))
  **  (IntArray.undef_full retval n )
  **  ((( &( "next" ) )) # Ptr  |-> retval)
  **  ((( &( "last" ) )) # Int  |-> ((-k) - 1 ))
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : (n = ((@Zlength Z) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH6 : (Pre k seats )) (PreH7 : (answer = 0)) (PreH8 : (last = ((-k) - 1 ))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1 ) <= nearest)) (PreH12 : (nearest <= (n + k ))) (PreH13 : (RightNearest seats k (i + 1 ) nearest )) (PreH14 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.undef_seg next 0 (i + 1 ) )
  **  (IntArray.seg next (i + 1 ) n suffix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : (i >= 0)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH7 : (Pre k seats )) (PreH8 : (answer = 0)) (PreH9 : (last = ((-k) - 1 ))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= nearest)) (PreH13 : (nearest <= (n + k ))) (PreH14 : (RightNearest seats k (i + 1 ) nearest )) (PreH15 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.undef_seg next 0 (i + 1 ) )
  **  (IntArray.seg next (i + 1 ) n suffix )
|--
  “ (49 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 49) ”
.

Definition solver_safety_wit_10 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (i >= 0)) (PreH3 : (n = ((@Zlength Z) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH8 : (Pre k seats )) (PreH9 : (answer = 0)) (PreH10 : (last = ((-k) - 1 ))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= nearest)) (PreH14 : (nearest <= (n + k ))) (PreH15 : (RightNearest seats k (i + 1 ) nearest )) (PreH16 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  (IntArray.undef_seg next 0 i )
  **  (((next + (i * sizeof(INT)))) # Int  |-> i)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nearest" ) )) # Int  |-> i)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.seg next (i + 1 ) n suffix )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (i >= 0)) (PreH3 : (n = ((@Zlength Z) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH8 : (Pre k seats )) (PreH9 : (answer = 0)) (PreH10 : (last = ((-k) - 1 ))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= nearest)) (PreH14 : (nearest <= (n + k ))) (PreH15 : (RightNearest seats k (i + 1 ) nearest )) (PreH16 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  (IntArray.undef_seg next 0 i )
  **  (((next + (i * sizeof(INT)))) # Int  |-> i)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nearest" ) )) # Int  |-> i)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.seg next (i + 1 ) n suffix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (i >= 0)) (PreH3 : (n = ((@Zlength Z) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH8 : (Pre k seats )) (PreH9 : (answer = 0)) (PreH10 : (last = ((-k) - 1 ))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= nearest)) (PreH14 : (nearest <= (n + k ))) (PreH15 : (RightNearest seats k (i + 1 ) nearest )) (PreH16 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  (IntArray.undef_seg next 0 i )
  **  (((next + (i * sizeof(INT)))) # Int  |-> nearest)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.seg next (i + 1 ) n suffix )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (i >= 0)) (PreH3 : (n = ((@Zlength Z) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH8 : (Pre k seats )) (PreH9 : (answer = 0)) (PreH10 : (last = ((-k) - 1 ))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= nearest)) (PreH14 : (nearest <= (n + k ))) (PreH15 : (RightNearest seats k (i + 1 ) nearest )) (PreH16 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  (IntArray.undef_seg next 0 i )
  **  (((next + (i * sizeof(INT)))) # Int  |-> nearest)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.seg next (i + 1 ) n suffix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : (n = ((@Zlength Z) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH6 : (Pre k seats )) (PreH7 : (answer = 0)) (PreH8 : (last = ((-k) - 1 ))) (PreH9 : (0 <= nearest)) (PreH10 : (nearest <= (n + k ))) (PreH11 : (RightNearest seats k 0 nearest )) (PreH12 : (RightNearestSuffix seats k 0 next_values )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.full next n next_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_15 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH7 : (Pre k seats )) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((-k) - 1 ) <= last)) (PreH13 : (last < i)) (PreH14 : (0 <= nearest)) (PreH15 : (nearest <= (n + k ))) (PreH16 : (RightNearest seats k 0 nearest )) (PreH17 : (PrefixPlacementState seats k i last answer )) (PreH18 : (RightNearestSuffix seats k 0 next_values )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.full next n next_values )
|--
  “ (49 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 49) ”
.

Definition solver_safety_wit_16 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH8 : (Pre k seats )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((-k) - 1 ) <= last)) (PreH14 : (last < i)) (PreH15 : (0 <= nearest)) (PreH16 : (nearest <= (n + k ))) (PreH17 : (RightNearest seats k 0 nearest )) (PreH18 : (PrefixPlacementState seats k i last answer )) (PreH19 : (RightNearestSuffix seats k 0 next_values )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.full next n next_values )
|--
  “ ((i - last ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - last )) ”
.

Definition solver_safety_wit_17 :=
(
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : ((i - last ) > k)) (PreH2 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH9 : (Pre k seats )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1 ) <= last)) (PreH15 : (last < i)) (PreH16 : (0 <= nearest)) (PreH17 : (nearest <= (n + k ))) (PreH18 : (RightNearest seats k 0 nearest )) (PreH19 : (PrefixPlacementState seats k i last answer )) (PreH20 : (RightNearestSuffix seats k 0 next_values )),
  (IntArray.full next n next_values )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
|--
  “ (((Znth i next_values 0) - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i next_values 0) - i )) ”
) \/
(
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : ((i - last ) > k)) (PreH2 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH9 : (Pre k seats )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1 ) <= last)) (PreH15 : (last < i)) (PreH16 : (0 <= nearest)) (PreH17 : (nearest <= (n + k ))) (PreH18 : (RightNearest seats k 0 nearest )) (PreH19 : (PrefixPlacementState seats k i last answer )) (PreH20 : (RightNearestSuffix seats k 0 next_values )),
  (IntArray.full next n next_values )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
|--
  “ (((Znth i next_values 0) - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i next_values 0) - i )) ”
).

Definition solver_safety_wit_17_split_goal_1 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : ((i - last ) > k)) (PreH2 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH9 : (Pre k seats )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1 ) <= last)) (PreH15 : (last < i)) (PreH16 : (0 <= nearest)) (PreH17 : (nearest <= (n + k ))) (PreH18 : (RightNearest seats k 0 nearest )) (PreH19 : (PrefixPlacementState seats k i last answer )) (PreH20 : (RightNearestSuffix seats k 0 next_values )),
  (IntArray.full next n next_values )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
|--
  “ (((Znth i next_values 0) - i ) <= INT_MAX) ”
.

Definition solver_safety_wit_17_split_goal_2 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : ((i - last ) > k)) (PreH2 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH9 : (Pre k seats )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1 ) <= last)) (PreH15 : (last < i)) (PreH16 : (0 <= nearest)) (PreH17 : (nearest <= (n + k ))) (PreH18 : (RightNearest seats k 0 nearest )) (PreH19 : (PrefixPlacementState seats k i last answer )) (PreH20 : (RightNearestSuffix seats k 0 next_values )),
  (IntArray.full next n next_values )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
|--
  “ ((INT_MIN) <= ((Znth i next_values 0) - i )) ”
.

Definition solver_safety_wit_18 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : (((Znth i next_values 0) - i ) > k)) (PreH2 : ((i - last ) > k)) (PreH3 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH10 : (Pre k seats )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1 ) <= last)) (PreH16 : (last < i)) (PreH17 : (0 <= nearest)) (PreH18 : (nearest <= (n + k ))) (PreH19 : (RightNearest seats k 0 nearest )) (PreH20 : (PrefixPlacementState seats k i last answer )) (PreH21 : (RightNearestSuffix seats k 0 next_values )),
  (IntArray.full next n next_values )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
|--
  “ ((answer + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : (((Znth i next_values 0) - i ) > k)) (PreH2 : ((i - last ) > k)) (PreH3 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH10 : (Pre k seats )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1 ) <= last)) (PreH16 : (last < i)) (PreH17 : (0 <= nearest)) (PreH18 : (nearest <= (n + k ))) (PreH19 : (RightNearest seats k 0 nearest )) (PreH20 : (PrefixPlacementState seats k i last answer )) (PreH21 : (RightNearestSuffix seats k 0 next_values )),
  (IntArray.full next n next_values )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : (((Znth i next_values 0) - i ) > k)) (PreH2 : ((i - last ) > k)) (PreH3 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH10 : (Pre k seats )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1 ) <= last)) (PreH16 : (last < i)) (PreH17 : (0 <= nearest)) (PreH18 : (nearest <= (n + k ))) (PreH19 : (RightNearest seats k 0 nearest )) (PreH20 : (PrefixPlacementState seats k i last answer )) (PreH21 : (RightNearestSuffix seats k 0 next_values )),
  (IntArray.full next n next_values )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  ((( &( "last" ) )) # Int  |-> i)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : (((Znth i next_values 0) - i ) > k)) (PreH2 : ((i - last ) > k)) (PreH3 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH10 : (Pre k seats )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1 ) <= last)) (PreH16 : (last < i)) (PreH17 : (0 <= nearest)) (PreH18 : (nearest <= (n + k ))) (PreH19 : (RightNearest seats k 0 nearest )) (PreH20 : (PrefixPlacementState seats k i last answer )) (PreH21 : (RightNearestSuffix seats k 0 next_values )),
  (IntArray.full next n next_values )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  ((( &( "last" ) )) # Int  |-> i)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : ((i - last ) <= k)) (PreH2 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH9 : (Pre k seats )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1 ) <= last)) (PreH15 : (last < i)) (PreH16 : (0 <= nearest)) (PreH17 : (nearest <= (n + k ))) (PreH18 : (RightNearest seats k 0 nearest )) (PreH19 : (PrefixPlacementState seats k i last answer )) (PreH20 : (RightNearestSuffix seats k 0 next_values )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.full next n next_values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : ((i - last ) <= k)) (PreH2 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH9 : (Pre k seats )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1 ) <= last)) (PreH15 : (last < i)) (PreH16 : (0 <= nearest)) (PreH17 : (nearest <= (n + k ))) (PreH18 : (RightNearest seats k 0 nearest )) (PreH19 : (PrefixPlacementState seats k i last answer )) (PreH20 : (RightNearestSuffix seats k 0 next_values )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.full next n next_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : (((Znth i next_values 0) - i ) <= k)) (PreH2 : ((i - last ) > k)) (PreH3 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH10 : (Pre k seats )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1 ) <= last)) (PreH16 : (last < i)) (PreH17 : (0 <= nearest)) (PreH18 : (nearest <= (n + k ))) (PreH19 : (RightNearest seats k 0 nearest )) (PreH20 : (PrefixPlacementState seats k i last answer )) (PreH21 : (RightNearestSuffix seats k 0 next_values )),
  (IntArray.full next n next_values )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_25 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : (((Znth i next_values 0) - i ) <= k)) (PreH2 : ((i - last ) > k)) (PreH3 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH10 : (Pre k seats )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1 ) <= last)) (PreH16 : (last < i)) (PreH17 : (0 <= nearest)) (PreH18 : (nearest <= (n + k ))) (PreH19 : (RightNearest seats k 0 nearest )) (PreH20 : (PrefixPlacementState seats k i last answer )) (PreH21 : (RightNearestSuffix seats k 0 next_values )),
  (IntArray.full next n next_values )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_26 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH8 : (Pre k seats )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((-k) - 1 ) <= last)) (PreH14 : (last < i)) (PreH15 : (0 <= nearest)) (PreH16 : (nearest <= (n + k ))) (PreH17 : (RightNearest seats k 0 nearest )) (PreH18 : (PrefixPlacementState seats k i last answer )) (PreH19 : (RightNearestSuffix seats k 0 next_values )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> i)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.full next n next_values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_27 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH8 : (Pre k seats )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((-k) - 1 ) <= last)) (PreH14 : (last < i)) (PreH15 : (0 <= nearest)) (PreH16 : (nearest <= (n + k ))) (PreH17 : (RightNearest seats k 0 nearest )) (PreH18 : (PrefixPlacementState seats k i last answer )) (PreH19 : (RightNearestSuffix seats k 0 next_values )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "last" ) )) # Int  |-> i)
  **  ((( &( "nearest" ) )) # Int  |-> nearest)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.full next n next_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (seats)))) (PreH5 : (((@Zlength Z) (seats)) <= 200000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (seats)))) -> (((Znth i seats 0) = 48) \/ ((Znth i seats 0) = 49)))) (PreH7 : (Pre k seats )),
  (IntArray.undef_full retval n )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (suffix: (@list Z)) ,
  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (0 = 0) ”
  &&  “ (((-k) - 1 ) = ((-k) - 1 )) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((n - 1 ) + 1 ) <= (n + k )) ”
  &&  “ ((n + k ) <= (n + k )) ”
  &&  “ (RightNearest seats k ((n - 1 ) + 1 ) (n + k ) ) ”
  &&  “ (RightNearestSuffix seats k ((n - 1 ) + 1 ) suffix ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg retval 0 ((n - 1 ) + 1 ) )
  **  (IntArray.seg retval ((n - 1 ) + 1 ) n suffix )
) \/
(
forall (seats: (@list Z)) (n: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Z) (seats)))) (PreH5 : (((@Zlength Z) (seats)) <= 200000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (seats)))) -> (((Znth i seats 0) = 48) \/ ((Znth i seats 0) = 49)))) (PreH7 : (Pre k seats )),
  (IntArray.undef_full retval n )
|--
  EX (suffix: (@list Z)) ,
  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((n - 1 ) + 1 ) <= (n + k )) ”
  &&  “ ((n + k ) <= (n + k )) ”
  &&  “ (RightNearest seats k ((n - 1 ) + 1 ) (n + k ) ) ”
  &&  “ (RightNearestSuffix seats k ((n - 1 ) + 1 ) suffix ) ”
  &&  (IntArray.undef_seg retval 0 ((n - 1 ) + 1 ) )
  **  (IntArray.seg retval ((n - 1 ) + 1 ) n suffix )
).

Definition solver_entail_wit_2_1 :=
(
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (i >= 0)) (PreH3 : (n = ((@Zlength Z) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH8 : (Pre k seats )) (PreH9 : (answer = 0)) (PreH10 : (last = ((-k) - 1 ))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= nearest)) (PreH14 : (nearest <= (n + k ))) (PreH15 : (RightNearest seats k (i + 1 ) nearest )) (PreH16 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  (IntArray.undef_seg next 0 i )
  **  (((next + (i * sizeof(INT)))) # Int  |-> i)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.seg next (i + 1 ) n suffix )
|--
  EX (suffix_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (answer = 0) ”
  &&  “ (last = ((-k) - 1 )) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (((i - 1 ) + 1 ) <= i) ”
  &&  “ (i <= (n + k )) ”
  &&  “ (RightNearest seats k ((i - 1 ) + 1 ) i ) ”
  &&  “ (RightNearestSuffix seats k ((i - 1 ) + 1 ) suffix_2 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg next 0 ((i - 1 ) + 1 ) )
  **  (IntArray.seg next ((i - 1 ) + 1 ) n suffix_2 )
) \/
(
forall (seats: (@list Z)) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH4 : (i >= 0)) (PreH5 : (n = ((@Zlength Z) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH10 : (Pre k seats )) (PreH11 : (answer = 0)) (PreH12 : (last = ((-k) - 1 ))) (PreH13 : ((-1) <= i)) (PreH14 : (i < n)) (PreH15 : ((i + 1 ) <= nearest)) (PreH16 : (nearest <= (n + k ))) (PreH17 : (RightNearest seats k (i + 1 ) nearest )) (PreH18 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  (((next + (i * sizeof(INT)))) # Int  |-> i)
  **  (IntArray.seg next (i + 1 ) n suffix )
|--
  EX (suffix_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (answer = 0) ”
  &&  “ (last = ((-k) - 1 )) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (((i - 1 ) + 1 ) <= i) ”
  &&  “ (i <= (n + k )) ”
  &&  “ (RightNearest seats k ((i - 1 ) + 1 ) i ) ”
  &&  “ (RightNearestSuffix seats k ((i - 1 ) + 1 ) suffix_2 ) ”
  &&  (IntArray.seg next ((i - 1 ) + 1 ) n suffix_2 )
).

Definition solver_entail_wit_2_2 :=
(
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (i >= 0)) (PreH3 : (n = ((@Zlength Z) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH8 : (Pre k seats )) (PreH9 : (answer = 0)) (PreH10 : (last = ((-k) - 1 ))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= nearest)) (PreH14 : (nearest <= (n + k ))) (PreH15 : (RightNearest seats k (i + 1 ) nearest )) (PreH16 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  (IntArray.undef_seg next 0 i )
  **  (((next + (i * sizeof(INT)))) # Int  |-> nearest)
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.seg next (i + 1 ) n suffix )
|--
  EX (suffix_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (answer = 0) ”
  &&  “ (last = ((-k) - 1 )) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (((i - 1 ) + 1 ) <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k ((i - 1 ) + 1 ) nearest ) ”
  &&  “ (RightNearestSuffix seats k ((i - 1 ) + 1 ) suffix_2 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg next 0 ((i - 1 ) + 1 ) )
  **  (IntArray.seg next ((i - 1 ) + 1 ) n suffix_2 )
) \/
(
forall (seats: (@list Z)) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : (nearest <= INT_MAX)) (PreH2 : (nearest >= INT_MIN)) (PreH3 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH4 : (i >= 0)) (PreH5 : (n = ((@Zlength Z) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH10 : (Pre k seats )) (PreH11 : (answer = 0)) (PreH12 : (last = ((-k) - 1 ))) (PreH13 : ((-1) <= i)) (PreH14 : (i < n)) (PreH15 : ((i + 1 ) <= nearest)) (PreH16 : (nearest <= (n + k ))) (PreH17 : (RightNearest seats k (i + 1 ) nearest )) (PreH18 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  (((next + (i * sizeof(INT)))) # Int  |-> nearest)
  **  (IntArray.seg next (i + 1 ) n suffix )
|--
  EX (suffix_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (answer = 0) ”
  &&  “ (last = ((-k) - 1 )) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (((i - 1 ) + 1 ) <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k ((i - 1 ) + 1 ) nearest ) ”
  &&  “ (RightNearestSuffix seats k ((i - 1 ) + 1 ) suffix_2 ) ”
  &&  (IntArray.seg next ((i - 1 ) + 1 ) n suffix_2 )
).

Definition solver_entail_wit_3 :=
(
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : (i < 0)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH7 : (Pre k seats )) (PreH8 : (answer = 0)) (PreH9 : (last = ((-k) - 1 ))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= nearest)) (PreH13 : (nearest <= (n + k ))) (PreH14 : (RightNearest seats k (i + 1 ) nearest )) (PreH15 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg next 0 (i + 1 ) )
  **  (IntArray.seg next (i + 1 ) n suffix )
|--
  EX (next_values: (@list Z)) ,
  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (answer = 0) ”
  &&  “ (last = ((-k) - 1 )) ”
  &&  “ (0 <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k 0 nearest ) ”
  &&  “ (RightNearestSuffix seats k 0 next_values ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values )
) \/
(
forall (seats: (@list Z)) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : (i < 0)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH7 : (Pre k seats )) (PreH8 : (answer = 0)) (PreH9 : (last = ((-k) - 1 ))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= nearest)) (PreH13 : (nearest <= (n + k ))) (PreH14 : (RightNearest seats k (i + 1 ) nearest )) (PreH15 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  (IntArray.seg next (i + 1 ) n suffix )
|--
  EX (next_values: (@list Z)) ,
  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (answer = 0) ”
  &&  “ (last = ((-k) - 1 )) ”
  &&  “ (0 <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k 0 nearest ) ”
  &&  “ (RightNearestSuffix seats k 0 next_values ) ”
  &&  (IntArray.full next n next_values )
).

Definition solver_entail_wit_4 :=
(
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : (n = ((@Zlength Z) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH6 : (Pre k seats )) (PreH7 : (answer = 0)) (PreH8 : (last = ((-k) - 1 ))) (PreH9 : (0 <= nearest)) (PreH10 : (nearest <= (n + k ))) (PreH11 : (RightNearest seats k 0 nearest )) (PreH12 : (RightNearestSuffix seats k 0 next_values )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values )
|--
  EX (next_values_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 0) ”
  &&  “ (((-k) - 1 ) <= last) ”
  &&  “ (last < 0) ”
  &&  “ (0 <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k 0 nearest ) ”
  &&  “ (PrefixPlacementState seats k 0 last answer ) ”
  &&  “ (RightNearestSuffix seats k 0 next_values_2 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values_2 )
) \/
(
forall (seats: (@list Z)) (n: Z) (k: Z) (next_values: (@list Z)) (answer: Z) (last: Z) (nearest: Z)  (PreH1 : (n = ((@Zlength Z) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH6 : (Pre k seats )) (PreH7 : (answer = 0)) (PreH8 : (last = ((-k) - 1 ))) (PreH9 : (0 <= nearest)) (PreH10 : (nearest <= (n + k ))) (PreH11 : (RightNearest seats k 0 nearest )) (PreH12 : (RightNearestSuffix seats k 0 next_values )),
  TT && emp 
|--
  “ (PrefixPlacementState seats k 0 ((-k) - 1 ) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (seats: (@list Z)) (n: Z) (k: Z) (next_values: (@list Z)) (answer: Z) (last: Z) (nearest: Z)  (PreH1 : (n = ((@Zlength Z) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH6 : (Pre k seats )) (PreH7 : (answer = 0)) (PreH8 : (last = ((-k) - 1 ))) (PreH9 : (0 <= nearest)) (PreH10 : (nearest <= (n + k ))) (PreH11 : (RightNearest seats k 0 nearest )) (PreH12 : (RightNearestSuffix seats k 0 next_values )),
  (PrefixPlacementState seats k 0 ((-k) - 1 ) 0 )
.

Definition solver_entail_wit_5_1 :=
(
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : (((Znth i next_values 0) - i ) > k)) (PreH2 : ((i - last ) > k)) (PreH3 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH10 : (Pre k seats )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1 ) <= last)) (PreH16 : (last < i)) (PreH17 : (0 <= nearest)) (PreH18 : (nearest <= (n + k ))) (PreH19 : (RightNearest seats k 0 nearest )) (PreH20 : (PrefixPlacementState seats k i last answer )) (PreH21 : (RightNearestSuffix seats k 0 next_values )),
  (IntArray.full next n next_values )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (next_values_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (answer + 1 )) ”
  &&  “ ((answer + 1 ) <= (i + 1 )) ”
  &&  “ (((-k) - 1 ) <= i) ”
  &&  “ (i < (i + 1 )) ”
  &&  “ (0 <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k 0 nearest ) ”
  &&  “ (PrefixPlacementState seats k (i + 1 ) i (answer + 1 ) ) ”
  &&  “ (RightNearestSuffix seats k 0 next_values_2 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values_2 )
) \/
(
forall (seats: (@list Z)) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z)  (PreH1 : (((Znth i next_values 0) - i ) > k)) (PreH2 : ((i - last ) > k)) (PreH3 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH10 : (Pre k seats )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1 ) <= last)) (PreH16 : (last < i)) (PreH17 : (0 <= nearest)) (PreH18 : (nearest <= (n + k ))) (PreH19 : (RightNearest seats k 0 nearest )) (PreH20 : (PrefixPlacementState seats k i last answer )) (PreH21 : (RightNearestSuffix seats k 0 next_values )),
  TT && emp 
|--
  “ (PrefixPlacementState seats k (i + 1 ) i (answer + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_5_1_split_goal_1 :=
forall (seats: (@list Z)) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z)  (PreH1 : (((Znth i next_values 0) - i ) > k)) (PreH2 : ((i - last ) > k)) (PreH3 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH10 : (Pre k seats )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1 ) <= last)) (PreH16 : (last < i)) (PreH17 : (0 <= nearest)) (PreH18 : (nearest <= (n + k ))) (PreH19 : (RightNearest seats k 0 nearest )) (PreH20 : (PrefixPlacementState seats k i last answer )) (PreH21 : (RightNearestSuffix seats k 0 next_values )),
  (PrefixPlacementState seats k (i + 1 ) i (answer + 1 ) )
.

Definition solver_entail_wit_5_2 :=
(
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : ((i - last ) <= k)) (PreH2 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH9 : (Pre k seats )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1 ) <= last)) (PreH15 : (last < i)) (PreH16 : (0 <= nearest)) (PreH17 : (nearest <= (n + k ))) (PreH18 : (RightNearest seats k 0 nearest )) (PreH19 : (PrefixPlacementState seats k i last answer )) (PreH20 : (RightNearestSuffix seats k 0 next_values )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values )
|--
  EX (next_values_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (((-k) - 1 ) <= last) ”
  &&  “ (last < (i + 1 )) ”
  &&  “ (0 <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k 0 nearest ) ”
  &&  “ (PrefixPlacementState seats k (i + 1 ) last answer ) ”
  &&  “ (RightNearestSuffix seats k 0 next_values_2 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values_2 )
) \/
(
forall (seats: (@list Z)) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z)  (PreH1 : ((i - last ) <= k)) (PreH2 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH9 : (Pre k seats )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1 ) <= last)) (PreH15 : (last < i)) (PreH16 : (0 <= nearest)) (PreH17 : (nearest <= (n + k ))) (PreH18 : (RightNearest seats k 0 nearest )) (PreH19 : (PrefixPlacementState seats k i last answer )) (PreH20 : (RightNearestSuffix seats k 0 next_values )),
  TT && emp 
|--
  “ (PrefixPlacementState seats k (i + 1 ) last answer ) ”
  &&  emp
).

Definition solver_entail_wit_5_2_split_goal_1 :=
forall (seats: (@list Z)) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z)  (PreH1 : ((i - last ) <= k)) (PreH2 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH9 : (Pre k seats )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1 ) <= last)) (PreH15 : (last < i)) (PreH16 : (0 <= nearest)) (PreH17 : (nearest <= (n + k ))) (PreH18 : (RightNearest seats k 0 nearest )) (PreH19 : (PrefixPlacementState seats k i last answer )) (PreH20 : (RightNearestSuffix seats k 0 next_values )),
  (PrefixPlacementState seats k (i + 1 ) last answer )
.

Definition solver_entail_wit_5_3 :=
(
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : (((Znth i next_values 0) - i ) <= k)) (PreH2 : ((i - last ) > k)) (PreH3 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH10 : (Pre k seats )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1 ) <= last)) (PreH16 : (last < i)) (PreH17 : (0 <= nearest)) (PreH18 : (nearest <= (n + k ))) (PreH19 : (RightNearest seats k 0 nearest )) (PreH20 : (PrefixPlacementState seats k i last answer )) (PreH21 : (RightNearestSuffix seats k 0 next_values )),
  (IntArray.full next n next_values )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (next_values_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (((-k) - 1 ) <= last) ”
  &&  “ (last < (i + 1 )) ”
  &&  “ (0 <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k 0 nearest ) ”
  &&  “ (PrefixPlacementState seats k (i + 1 ) last answer ) ”
  &&  “ (RightNearestSuffix seats k 0 next_values_2 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values_2 )
) \/
(
forall (seats: (@list Z)) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z)  (PreH1 : (((Znth i next_values 0) - i ) <= k)) (PreH2 : ((i - last ) > k)) (PreH3 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH10 : (Pre k seats )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1 ) <= last)) (PreH16 : (last < i)) (PreH17 : (0 <= nearest)) (PreH18 : (nearest <= (n + k ))) (PreH19 : (RightNearest seats k 0 nearest )) (PreH20 : (PrefixPlacementState seats k i last answer )) (PreH21 : (RightNearestSuffix seats k 0 next_values )),
  TT && emp 
|--
  “ (PrefixPlacementState seats k (i + 1 ) last answer ) ”
  &&  emp
).

Definition solver_entail_wit_5_3_split_goal_1 :=
forall (seats: (@list Z)) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z)  (PreH1 : (((Znth i next_values 0) - i ) <= k)) (PreH2 : ((i - last ) > k)) (PreH3 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Z) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH10 : (Pre k seats )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1 ) <= last)) (PreH16 : (last < i)) (PreH17 : (0 <= nearest)) (PreH18 : (nearest <= (n + k ))) (PreH19 : (RightNearest seats k 0 nearest )) (PreH20 : (PrefixPlacementState seats k i last answer )) (PreH21 : (RightNearestSuffix seats k 0 next_values )),
  (PrefixPlacementState seats k (i + 1 ) last answer )
.

Definition solver_entail_wit_5_4 :=
(
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH8 : (Pre k seats )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((-k) - 1 ) <= last)) (PreH14 : (last < i)) (PreH15 : (0 <= nearest)) (PreH16 : (nearest <= (n + k ))) (PreH17 : (RightNearest seats k 0 nearest )) (PreH18 : (PrefixPlacementState seats k i last answer )) (PreH19 : (RightNearestSuffix seats k 0 next_values )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values )
|--
  EX (next_values_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (((-k) - 1 ) <= i) ”
  &&  “ (i < (i + 1 )) ”
  &&  “ (0 <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k 0 nearest ) ”
  &&  “ (PrefixPlacementState seats k (i + 1 ) i answer ) ”
  &&  “ (RightNearestSuffix seats k 0 next_values_2 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values_2 )
) \/
(
forall (seats: (@list Z)) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z)  (PreH1 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH8 : (Pre k seats )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((-k) - 1 ) <= last)) (PreH14 : (last < i)) (PreH15 : (0 <= nearest)) (PreH16 : (nearest <= (n + k ))) (PreH17 : (RightNearest seats k 0 nearest )) (PreH18 : (PrefixPlacementState seats k i last answer )) (PreH19 : (RightNearestSuffix seats k 0 next_values )),
  TT && emp 
|--
  “ (PrefixPlacementState seats k (i + 1 ) i answer ) ”
  &&  emp
).

Definition solver_entail_wit_5_4_split_goal_1 :=
forall (seats: (@list Z)) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z)  (PreH1 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH8 : (Pre k seats )) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((-k) - 1 ) <= last)) (PreH14 : (last < i)) (PreH15 : (0 <= nearest)) (PreH16 : (nearest <= (n + k ))) (PreH17 : (RightNearest seats k 0 nearest )) (PreH18 : (PrefixPlacementState seats k i last answer )) (PreH19 : (RightNearestSuffix seats k 0 next_values )),
  (PrefixPlacementState seats k (i + 1 ) i answer )
.

Definition solver_entail_wit_6 :=
(
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH7 : (Pre k seats )) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((-k) - 1 ) <= last)) (PreH13 : (last < i)) (PreH14 : (0 <= nearest)) (PreH15 : (nearest <= (n + k ))) (PreH16 : (RightNearest seats k 0 nearest )) (PreH17 : (PrefixPlacementState seats k i last answer )) (PreH18 : (RightNearestSuffix seats k 0 next_values )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values )
|--
  EX (next_values_2: (@list Z)) ,
  “ (((-k) - 1 ) <= last) ”
  &&  “ (last < n) ”
  &&  “ (0 <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k 0 nearest ) ”
  &&  “ (PrefixPlacementState seats k n last answer ) ”
  &&  “ (Spec k seats answer ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values_2 )
) \/
(
forall (seats: (@list Z)) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH7 : (Pre k seats )) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((-k) - 1 ) <= last)) (PreH13 : (last < i)) (PreH14 : (0 <= nearest)) (PreH15 : (nearest <= (n + k ))) (PreH16 : (RightNearest seats k 0 nearest )) (PreH17 : (PrefixPlacementState seats k i last answer )) (PreH18 : (RightNearestSuffix seats k 0 next_values )),
  TT && emp 
|--
  “ (Spec k seats answer ) ”
  &&  “ (PrefixPlacementState seats k n last answer ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (seats: (@list Z)) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH7 : (Pre k seats )) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((-k) - 1 ) <= last)) (PreH13 : (last < i)) (PreH14 : (0 <= nearest)) (PreH15 : (nearest <= (n + k ))) (PreH16 : (RightNearest seats k 0 nearest )) (PreH17 : (PrefixPlacementState seats k i last answer )) (PreH18 : (RightNearestSuffix seats k 0 next_values )),
  (Spec k seats answer )
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (seats: (@list Z)) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH7 : (Pre k seats )) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((-k) - 1 ) <= last)) (PreH13 : (last < i)) (PreH14 : (0 <= nearest)) (PreH15 : (nearest <= (n + k ))) (PreH16 : (RightNearest seats k 0 nearest )) (PreH17 : (PrefixPlacementState seats k i last answer )) (PreH18 : (RightNearestSuffix seats k 0 next_values )),
  (PrefixPlacementState seats k n last answer )
.

Definition solver_return_wit_1 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (last: Z) (nearest: Z) (answer: Z)  (PreH1 : (((-k) - 1 ) <= last)) (PreH2 : (last < n)) (PreH3 : (0 <= nearest)) (PreH4 : (nearest <= (n + k ))) (PreH5 : (RightNearest seats k 0 nearest )) (PreH6 : (PrefixPlacementState seats k n last answer )) (PreH7 : (Spec k seats answer )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (Spec k seats answer ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_1 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Z) (seats)))) (PreH4 : (((@Zlength Z) (seats)) <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (seats)))) -> (((Znth i seats 0) = 48) \/ ((Znth i seats 0) = 49)))) (PreH6 : (Pre k seats )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (0 <= n) ”
  &&  “ ((n * sizeof(INT) ) = (n * sizeof(INT) )) ”
  &&  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (seats))) ”
  &&  “ (((@Zlength Z) (seats)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (seats)))) -> (((Znth i seats 0) = 48) \/ ((Znth i seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_2 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : (i >= 0)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH7 : (Pre k seats )) (PreH8 : (answer = 0)) (PreH9 : (last = ((-k) - 1 ))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1 ) <= nearest)) (PreH13 : (nearest <= (n + k ))) (PreH14 : (RightNearest seats k (i + 1 ) nearest )) (PreH15 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg next 0 (i + 1 ) )
  **  (IntArray.seg next (i + 1 ) n suffix )
|--
  “ (i >= 0) ”
  &&  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (answer = 0) ”
  &&  “ (last = ((-k) - 1 )) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k (i + 1 ) nearest ) ”
  &&  “ (RightNearestSuffix seats k (i + 1 ) suffix ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg next 0 (i + 1 ) )
  **  (IntArray.seg next (i + 1 ) n suffix )
.

Definition solver_partial_solve_wit_3 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) = 49)) (PreH2 : (i >= 0)) (PreH3 : (n = ((@Zlength Z) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH8 : (Pre k seats )) (PreH9 : (answer = 0)) (PreH10 : (last = ((-k) - 1 ))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= nearest)) (PreH14 : (nearest <= (n + k ))) (PreH15 : (RightNearest seats k (i + 1 ) nearest )) (PreH16 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg next 0 (i + 1 ) )
  **  (IntArray.seg next (i + 1 ) n suffix )
|--
  “ ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) = 49) ”
  &&  “ (i >= 0) ”
  &&  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (answer = 0) ”
  &&  “ (last = ((-k) - 1 )) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k (i + 1 ) nearest ) ”
  &&  “ (RightNearestSuffix seats k (i + 1 ) suffix ) ”
  &&  (((next + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i next i 0 (i + 1 ) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.seg next (i + 1 ) n suffix )
.

Definition solver_partial_solve_wit_4 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (suffix: (@list Z)) (answer: Z) (last: Z) (i: Z) (nearest: Z) (next: Z)  (PreH1 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH2 : (i >= 0)) (PreH3 : (n = ((@Zlength Z) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH8 : (Pre k seats )) (PreH9 : (answer = 0)) (PreH10 : (last = ((-k) - 1 ))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1 ) <= nearest)) (PreH14 : (nearest <= (n + k ))) (PreH15 : (RightNearest seats k (i + 1 ) nearest )) (PreH16 : (RightNearestSuffix seats k (i + 1 ) suffix )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg next 0 (i + 1 ) )
  **  (IntArray.seg next (i + 1 ) n suffix )
|--
  “ ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49) ”
  &&  “ (i >= 0) ”
  &&  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (answer = 0) ”
  &&  “ (last = ((-k) - 1 )) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k (i + 1 ) nearest ) ”
  &&  “ (RightNearestSuffix seats k (i + 1 ) suffix ) ”
  &&  (((next + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i next i 0 (i + 1 ) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.seg next (i + 1 ) n suffix )
.

Definition solver_partial_solve_wit_5 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH7 : (Pre k seats )) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((-k) - 1 ) <= last)) (PreH13 : (last < i)) (PreH14 : (0 <= nearest)) (PreH15 : (nearest <= (n + k ))) (PreH16 : (RightNearest seats k 0 nearest )) (PreH17 : (PrefixPlacementState seats k i last answer )) (PreH18 : (RightNearestSuffix seats k 0 next_values )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((-k) - 1 ) <= last) ”
  &&  “ (last < i) ”
  &&  “ (0 <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k 0 nearest ) ”
  &&  “ (PrefixPlacementState seats k i last answer ) ”
  &&  “ (RightNearestSuffix seats k 0 next_values ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values )
.

Definition solver_partial_solve_wit_6 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (i: Z) (answer: Z) (last: Z) (nearest: Z) (next: Z)  (PreH1 : ((i - last ) > k)) (PreH2 : ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49)))) (PreH9 : (Pre k seats )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1 ) <= last)) (PreH15 : (last < i)) (PreH16 : (0 <= nearest)) (PreH17 : (nearest <= (n + k ))) (PreH18 : (RightNearest seats k 0 nearest )) (PreH19 : (PrefixPlacementState seats k i last answer )) (PreH20 : (RightNearestSuffix seats k 0 next_values )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values )
|--
  “ ((i - last ) > k) ”
  &&  “ ((Znth i ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) 0) <> 49) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j seats 0) = 48) \/ ((Znth j seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (((-k) - 1 ) <= last) ”
  &&  “ (last < i) ”
  &&  “ (0 <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k 0 nearest ) ”
  &&  “ (PrefixPlacementState seats k i last answer ) ”
  &&  “ (RightNearestSuffix seats k 0 next_values ) ”
  &&  (((next + (i * sizeof(INT)))) # Int  |-> (Znth i next_values 0))
  **  (IntArray.missing_i next i 0 n next_values )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_7 :=
forall (seats: (@list Z)) (s: Z) (n: Z) (k: Z) (next_values: (@list Z)) (last: Z) (nearest: Z) (answer: Z) (next: Z)  (PreH1 : (((-k) - 1 ) <= last)) (PreH2 : (last < n)) (PreH3 : (0 <= nearest)) (PreH4 : (nearest <= (n + k ))) (PreH5 : (RightNearest seats k 0 nearest )) (PreH6 : (PrefixPlacementState seats k n last answer )) (PreH7 : (Spec k seats answer )),
  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full next n next_values )
|--
  “ (((-k) - 1 ) <= last) ”
  &&  “ (last < n) ”
  &&  “ (0 <= nearest) ”
  &&  “ (nearest <= (n + k )) ”
  &&  “ (RightNearest seats k 0 nearest ) ”
  &&  “ (PrefixPlacementState seats k n last answer ) ”
  &&  “ (Spec k seats answer ) ”
  &&  (IntArray.full next n next_values )
  **  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_5_3 : solver_entail_wit_5_3.
Axiom proof_of_solver_entail_wit_5_4 : solver_entail_wit_5_4.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.

End VC_Correct.
