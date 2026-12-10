From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32], void)%ctype :=
  fun F =>
ALL (digits: (@list Z)),
HoareFun ([ * i8; i32; i32], void)%ctype
  (fun '((_ as d), ((_ as n), (_ as k))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((48 <= (Znth i digits 0)) /\ ((Znth i digits 0) <= 57))) ”
  &&  (CharArray.full d (n + 1 ) ((@app Z) (digits) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as d), ((_ as n), (_ as k))) (_ : unit) =>
  (EX (out: (@list Z)) ,
  “ (Spec digits k out ) ”
  &&  (CharArray.full d (n + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )))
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
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 19)) (PreH3 : (0 <= k)) (PreH4 : (k <= 100)) (PreH5 : (n = ((@Zlength Z) (digits)))) (PreH6 : ((Znth 0 digits 0) <> 48)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((48 <= (Znth i digits 0)) /\ ((Znth i digits 0) <= 57)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full d (n + 1 ) ((@app Z) (digits) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 <= k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (cur)) = n)) (PreH9 : ((Znth 0 digits 0) <> 48)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (GreedyProgress digits k cur i k_2 )) (PreH15 : (GreedySelectionReady cur i k_2 )),
  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z)  (PreH1 : (k_2 > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : (0 <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Z) (digits)))) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2 )) (PreH16 : (GreedySelectionReady cur i k_2 )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z)  (PreH1 : (k_2 > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : (0 <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Z) (digits)))) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2 )) (PreH16 : (GreedySelectionReady cur i k_2 )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (cur)) = n)) (PreH9 : ((Znth 0 digits 0) <> 48)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1 ) <= j)) (PreH15 : (j <= n)) (PreH16 : (j <= ((i + k_2 ) + 1 ))) (PreH17 : (i <= best)) (PreH18 : (best < j)) (PreH19 : (FirstMaximumPrefix cur i j best )) (PreH20 : (GreedyProgress digits k cur i k_2 )) (PreH21 : (GreedySelectionReady cur i k_2 )),
  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((j - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - i )) ”
.

Definition solver_safety_wit_6 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0) > (Znth best ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((j - i ) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : (0 < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Z) (digits)))) (PreH10 : (((@Zlength Z) (cur)) = n)) (PreH11 : ((Znth 0 digits 0) <> 48)) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2 ) + 1 ))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best )) (PreH22 : (GreedyProgress digits k cur i k_2 )) (PreH23 : (GreedySelectionReady cur i k_2 )),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0) > (Znth best ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((j - i ) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : (0 < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Z) (digits)))) (PreH10 : (((@Zlength Z) (cur)) = n)) (PreH11 : ((Znth 0 digits 0) <> 48)) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2 ) + 1 ))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best )) (PreH22 : (GreedyProgress digits k cur i k_2 )) (PreH23 : (GreedySelectionReady cur i k_2 )),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0) <= (Znth best ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((j - i ) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : (0 < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Z) (digits)))) (PreH10 : (((@Zlength Z) (cur)) = n)) (PreH11 : ((Znth 0 digits 0) <> 48)) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2 ) + 1 ))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best )) (PreH22 : (GreedyProgress digits k cur i k_2 )) (PreH23 : (GreedySelectionReady cur i k_2 )),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0) <= (Znth best ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((j - i ) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : (0 < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Z) (digits)))) (PreH10 : (((@Zlength Z) (cur)) = n)) (PreH11 : ((Znth 0 digits 0) <> 48)) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2 ) + 1 ))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best )) (PreH22 : (GreedyProgress digits k cur i k_2 )) (PreH23 : (GreedySelectionReady cur i k_2 )),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "k" ) )) # Int  |-> k_2)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "k" ) )) # Int  |-> k_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (CharArray.full d (n + 1 ) ((@replace_Znth Z) (j) ((Znth (j - 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "k" ) )) # Int  |-> k_2)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (CharArray.full d (n + 1 ) ((@replace_Znth Z) (j) ((Znth (j - 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "k" ) )) # Int  |-> k_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (CharArray.full d (n + 1 ) ((@replace_Znth Z) ((j - 1 )) ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0)) (((@replace_Znth Z) (j) ((Znth (j - 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))))))) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "k" ) )) # Int  |-> k_2)
|--
  “ ((k_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k_2 - 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (CharArray.full d (n + 1 ) ((@replace_Znth Z) ((j - 1 )) ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0)) (((@replace_Znth Z) (j) ((Znth (j - 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))))))) )
  **  ((( &( "tmp" ) )) # Char  |-> (Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "k" ) )) # Int  |-> k_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (CharArray.full d (n + 1 ) ((@replace_Znth Z) ((j - 1 )) ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0)) (((@replace_Znth Z) (j) ((Znth (j - 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))))))) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "k" ) )) # Int  |-> (k_2 - 1 ))
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (CharArray.full d (n + 1 ) ((@replace_Znth Z) ((j - 1 )) ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0)) (((@replace_Znth Z) (j) ((Znth (j - 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))))))) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "k" ) )) # Int  |-> (k_2 - 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 19)) (PreH3 : (0 <= k)) (PreH4 : (k <= 100)) (PreH5 : (n = ((@Zlength Z) (digits)))) (PreH6 : ((Znth 0 digits 0) <> 48)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((48 <= (Znth i digits 0)) /\ ((Znth i digits 0) <= 57)))),
  (CharArray.full d (n + 1 ) ((@app Z) (digits) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (cur: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (GreedyProgress digits k cur 0 k ) ”
  &&  “ (GreedySelectionReady cur 0 k ) ”
  &&  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (digits: (@list Z)) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 19)) (PreH3 : (0 <= k)) (PreH4 : (k <= 100)) (PreH5 : (n = ((@Zlength Z) (digits)))) (PreH6 : ((Znth 0 digits 0) <> 48)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((48 <= (Znth i digits 0)) /\ ((Znth i digits 0) <= 57)))),
  TT && emp 
|--
  “ (GreedySelectionReady digits 0 k ) ”
  &&  “ (GreedyProgress digits k digits 0 k ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (digits: (@list Z)) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 19)) (PreH3 : (0 <= k)) (PreH4 : (k <= 100)) (PreH5 : (n = ((@Zlength Z) (digits)))) (PreH6 : ((Znth 0 digits 0) <> 48)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((48 <= (Znth i digits 0)) /\ ((Znth i digits 0) <= 57)))),
  (GreedySelectionReady digits 0 k )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (digits: (@list Z)) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 19)) (PreH3 : (0 <= k)) (PreH4 : (k <= 100)) (PreH5 : (n = ((@Zlength Z) (digits)))) (PreH6 : ((Znth 0 digits 0) <> 48)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((48 <= (Znth i digits 0)) /\ ((Znth i digits 0) <= 57)))),
  (GreedyProgress digits k digits 0 k )
.

Definition solver_entail_wit_2 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z)  (PreH1 : (k_2 > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : (0 <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Z) (digits)))) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2 )) (PreH16 : (GreedySelectionReady cur i k_2 )),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (cur_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ (((@Zlength Z) (cur_2)) = n) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur_2 0)) /\ ((Znth p cur_2 0) <= 57))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) <= ((i + k_2 ) + 1 )) ”
  &&  “ (i <= i) ”
  &&  “ (i < (i + 1 )) ”
  &&  “ (FirstMaximumPrefix cur_2 i (i + 1 ) i ) ”
  &&  “ (GreedyProgress digits k cur_2 i k_2 ) ”
  &&  “ (GreedySelectionReady cur_2 i k_2 ) ”
  &&  (CharArray.full d (n + 1 ) ((@app Z) (cur_2) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (digits: (@list Z)) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z)  (PreH1 : (k_2 > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : (0 <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Z) (digits)))) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2 )) (PreH16 : (GreedySelectionReady cur i k_2 )),
  TT && emp 
|--
  “ (FirstMaximumPrefix cur i (i + 1 ) i ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (digits: (@list Z)) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z)  (PreH1 : (k_2 > 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : (0 <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Z) (digits)))) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2 )) (PreH16 : (GreedySelectionReady cur i k_2 )),
  (FirstMaximumPrefix cur i (i + 1 ) i )
.

Definition solver_entail_wit_3_1 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0) > (Znth best ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((j - i ) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : (0 < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Z) (digits)))) (PreH10 : (((@Zlength Z) (cur)) = n)) (PreH11 : ((Znth 0 digits 0) <> 48)) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2 ) + 1 ))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best )) (PreH22 : (GreedyProgress digits k cur i k_2 )) (PreH23 : (GreedySelectionReady cur i k_2 )),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (cur_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ (((@Zlength Z) (cur_2)) = n) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur_2 0)) /\ ((Znth p cur_2 0) <= 57))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ ((j + 1 ) <= ((i + k_2 ) + 1 )) ”
  &&  “ (i <= j) ”
  &&  “ (j < (j + 1 )) ”
  &&  “ (FirstMaximumPrefix cur_2 i (j + 1 ) j ) ”
  &&  “ (GreedyProgress digits k cur_2 i k_2 ) ”
  &&  “ (GreedySelectionReady cur_2 i k_2 ) ”
  &&  (CharArray.full d (n + 1 ) ((@app Z) (cur_2) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (digits: (@list Z)) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0) > (Znth best ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((j - i ) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : (0 < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Z) (digits)))) (PreH10 : (((@Zlength Z) (cur)) = n)) (PreH11 : ((Znth 0 digits 0) <> 48)) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2 ) + 1 ))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best )) (PreH22 : (GreedyProgress digits k cur i k_2 )) (PreH23 : (GreedySelectionReady cur i k_2 )),
  TT && emp 
|--
  “ (FirstMaximumPrefix cur i (j + 1 ) j ) ”
  &&  emp
).

Definition solver_entail_wit_3_1_split_goal_1 :=
forall (digits: (@list Z)) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0) > (Znth best ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((j - i ) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : (0 < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Z) (digits)))) (PreH10 : (((@Zlength Z) (cur)) = n)) (PreH11 : ((Znth 0 digits 0) <> 48)) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2 ) + 1 ))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best )) (PreH22 : (GreedyProgress digits k cur i k_2 )) (PreH23 : (GreedySelectionReady cur i k_2 )),
  (FirstMaximumPrefix cur i (j + 1 ) j )
.

Definition solver_entail_wit_3_2 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0) <= (Znth best ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((j - i ) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : (0 < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Z) (digits)))) (PreH10 : (((@Zlength Z) (cur)) = n)) (PreH11 : ((Znth 0 digits 0) <> 48)) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2 ) + 1 ))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best )) (PreH22 : (GreedyProgress digits k cur i k_2 )) (PreH23 : (GreedySelectionReady cur i k_2 )),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (cur_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ (((@Zlength Z) (cur_2)) = n) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur_2 0)) /\ ((Znth p cur_2 0) <= 57))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ ((j + 1 ) <= ((i + k_2 ) + 1 )) ”
  &&  “ (i <= best) ”
  &&  “ (best < (j + 1 )) ”
  &&  “ (FirstMaximumPrefix cur_2 i (j + 1 ) best ) ”
  &&  “ (GreedyProgress digits k cur_2 i k_2 ) ”
  &&  “ (GreedySelectionReady cur_2 i k_2 ) ”
  &&  (CharArray.full d (n + 1 ) ((@app Z) (cur_2) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (digits: (@list Z)) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0) <= (Znth best ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((j - i ) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : (0 < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Z) (digits)))) (PreH10 : (((@Zlength Z) (cur)) = n)) (PreH11 : ((Znth 0 digits 0) <> 48)) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2 ) + 1 ))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best )) (PreH22 : (GreedyProgress digits k cur i k_2 )) (PreH23 : (GreedySelectionReady cur i k_2 )),
  TT && emp 
|--
  “ (FirstMaximumPrefix cur i (j + 1 ) best ) ”
  &&  emp
).

Definition solver_entail_wit_3_2_split_goal_1 :=
forall (digits: (@list Z)) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0) <= (Znth best ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((j - i ) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : (0 < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Z) (digits)))) (PreH10 : (((@Zlength Z) (cur)) = n)) (PreH11 : ((Znth 0 digits 0) <> 48)) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2 ) + 1 ))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best )) (PreH22 : (GreedyProgress digits k cur i k_2 )) (PreH23 : (GreedySelectionReady cur i k_2 )),
  (FirstMaximumPrefix cur i (j + 1 ) best )
.

Definition solver_entail_wit_4_1 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (cur)) = n)) (PreH9 : ((Znth 0 digits 0) <> 48)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1 ) <= j)) (PreH15 : (j <= n)) (PreH16 : (j <= ((i + k_2 ) + 1 ))) (PreH17 : (i <= best)) (PreH18 : (best < j)) (PreH19 : (FirstMaximumPrefix cur i j best )) (PreH20 : (GreedyProgress digits k cur i k_2 )) (PreH21 : (GreedySelectionReady cur i k_2 )),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (before: (@list Z))  (cur_2: (@list Z))  (start_k: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 < start_k) ”
  &&  “ (start_k <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ (((@Zlength Z) (before)) = n) ”
  &&  “ (((@Zlength Z) (cur_2)) = n) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur_2 0)) /\ ((Znth p cur_2 0) <= 57))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= best) ”
  &&  “ (best <= best) ”
  &&  “ (best < n) ”
  &&  “ ((best - i ) <= start_k) ”
  &&  “ (k_2 = (start_k - (best - best ) )) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= start_k) ”
  &&  “ (ReachableFirstMaximum before i start_k best ) ”
  &&  “ (GreedyProgress digits k before i start_k ) ”
  &&  “ (GreedySelectionReady before i start_k ) ”
  &&  “ (GreedyExchangeClosure before i start_k best ) ”
  &&  “ (cur_2 = (move_left (before) (best) (best))) ”
  &&  (CharArray.full d (n + 1 ) ((@app Z) (cur_2) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (digits: (@list Z)) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (cur)) = n)) (PreH9 : ((Znth 0 digits 0) <> 48)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1 ) <= j)) (PreH15 : (j <= n)) (PreH16 : (j <= ((i + k_2 ) + 1 ))) (PreH17 : (i <= best)) (PreH18 : (best < j)) (PreH19 : (FirstMaximumPrefix cur i j best )) (PreH20 : (GreedyProgress digits k cur i k_2 )) (PreH21 : (GreedySelectionReady cur i k_2 )),
  TT && emp 
|--
  EX (start_k: Z) ,
  “ (((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) = ((@app Z) ((move_left (digits) (best) (best))) (((@cons Z) (0) ((@nil Z)))))) ”
  &&  “ (0 < start_k) ”
  &&  “ (start_k <= k) ”
  &&  “ (((@Zlength Z) ((move_left (digits) (best) (best)))) = ((@Zlength Z) (digits))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (digits)))) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (digits)))) -> ((48 <= (Znth p (move_left (digits) (best) (best)) 0)) /\ ((Znth p (move_left (digits) (best) (best)) 0) <= 57))) ”
  &&  “ (best <= best) ”
  &&  “ (best < ((@Zlength Z) (digits))) ”
  &&  “ ((best - i ) <= start_k) ”
  &&  “ (k_2 = (start_k - (best - best ) )) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= start_k) ”
  &&  “ (ReachableFirstMaximum digits i start_k best ) ”
  &&  “ (GreedyProgress digits k digits i start_k ) ”
  &&  “ (GreedySelectionReady digits i start_k ) ”
  &&  “ (GreedyExchangeClosure digits i start_k best ) ”
  &&  emp
).

Definition solver_entail_wit_4_2 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : ((j - i ) > k_2)) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : (0 < k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Z) (digits)))) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((i + 1 ) <= j)) (PreH16 : (j <= n)) (PreH17 : (j <= ((i + k_2 ) + 1 ))) (PreH18 : (i <= best)) (PreH19 : (best < j)) (PreH20 : (FirstMaximumPrefix cur i j best )) (PreH21 : (GreedyProgress digits k cur i k_2 )) (PreH22 : (GreedySelectionReady cur i k_2 )),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (before: (@list Z))  (cur_2: (@list Z))  (start_k: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 < start_k) ”
  &&  “ (start_k <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ (((@Zlength Z) (before)) = n) ”
  &&  “ (((@Zlength Z) (cur_2)) = n) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur_2 0)) /\ ((Znth p cur_2 0) <= 57))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= best) ”
  &&  “ (best <= best) ”
  &&  “ (best < n) ”
  &&  “ ((best - i ) <= start_k) ”
  &&  “ (k_2 = (start_k - (best - best ) )) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= start_k) ”
  &&  “ (ReachableFirstMaximum before i start_k best ) ”
  &&  “ (GreedyProgress digits k before i start_k ) ”
  &&  “ (GreedySelectionReady before i start_k ) ”
  &&  “ (GreedyExchangeClosure before i start_k best ) ”
  &&  “ (cur_2 = (move_left (before) (best) (best))) ”
  &&  (CharArray.full d (n + 1 ) ((@app Z) (cur_2) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (digits: (@list Z)) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : ((j - i ) > k_2)) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : (0 < k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Z) (digits)))) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((i + 1 ) <= j)) (PreH16 : (j <= n)) (PreH17 : (j <= ((i + k_2 ) + 1 ))) (PreH18 : (i <= best)) (PreH19 : (best < j)) (PreH20 : (FirstMaximumPrefix cur i j best )) (PreH21 : (GreedyProgress digits k cur i k_2 )) (PreH22 : (GreedySelectionReady cur i k_2 )),
  TT && emp 
|--
  EX (start_k: Z) ,
  “ (((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) = ((@app Z) ((move_left (digits) (best) (best))) (((@cons Z) (0) ((@nil Z)))))) ”
  &&  “ (0 < start_k) ”
  &&  “ (start_k <= k) ”
  &&  “ (((@Zlength Z) ((move_left (digits) (best) (best)))) = ((@Zlength Z) (digits))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (digits)))) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (digits)))) -> ((48 <= (Znth p (move_left (digits) (best) (best)) 0)) /\ ((Znth p (move_left (digits) (best) (best)) 0) <= 57))) ”
  &&  “ (best <= best) ”
  &&  “ (best < ((@Zlength Z) (digits))) ”
  &&  “ ((best - i ) <= start_k) ”
  &&  “ (k_2 = (start_k - (best - best ) )) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= start_k) ”
  &&  “ (ReachableFirstMaximum digits i start_k best ) ”
  &&  “ (GreedyProgress digits k digits i start_k ) ”
  &&  “ (GreedySelectionReady digits i start_k ) ”
  &&  “ (GreedyExchangeClosure digits i start_k best ) ”
  &&  emp
).

Definition solver_entail_wit_5 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (CharArray.full d (n + 1 ) ((@replace_Znth Z) ((j - 1 )) ((Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0)) (((@replace_Znth Z) (j) ((Znth (j - 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))))))) )
|--
  EX (before_2: (@list Z))  (cur_2: (@list Z))  (start_k_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 < start_k_2) ”
  &&  “ (start_k_2 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ (((@Zlength Z) (before_2)) = n) ”
  &&  “ (((@Zlength Z) (cur_2)) = n) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before_2 0)) /\ ((Znth p before_2 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur_2 0)) /\ ((Znth p cur_2 0) <= 57))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= (j - 1 )) ”
  &&  “ ((j - 1 ) <= best) ”
  &&  “ (best < n) ”
  &&  “ ((best - i ) <= start_k_2) ”
  &&  “ ((k_2 - 1 ) = (start_k_2 - (best - (j - 1 ) ) )) ”
  &&  “ (0 <= (k_2 - 1 )) ”
  &&  “ ((k_2 - 1 ) <= start_k_2) ”
  &&  “ (ReachableFirstMaximum before_2 i start_k_2 best ) ”
  &&  “ (GreedyProgress digits k before_2 i start_k_2 ) ”
  &&  “ (GreedySelectionReady before_2 i start_k_2 ) ”
  &&  “ (GreedyExchangeClosure before_2 i start_k_2 best ) ”
  &&  “ (cur_2 = (move_left (before_2) (best) ((j - 1 )))) ”
  &&  (CharArray.full d (n + 1 ) ((@app Z) (cur_2) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (digits: (@list Z)) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  TT && emp 
|--
  EX (start_k_2: Z) ,
  “ (((@replace_Znth Z) ((j - 1 )) ((Znth j ((@app Z) ((move_left (before) (best) (j))) (((@cons Z) (0) ((@nil Z))))) 0)) (((@replace_Znth Z) (j) ((Znth (j - 1 ) ((@app Z) ((move_left (before) (best) (j))) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) ((move_left (before) (best) (j))) (((@cons Z) (0) ((@nil Z))))))))) = ((@app Z) ((move_left (digits) (best) ((j - 1 )))) (((@cons Z) (0) ((@nil Z)))))) ”
  &&  “ (0 < start_k_2) ”
  &&  “ (start_k_2 <= k) ”
  &&  “ (((@Zlength Z) ((move_left (digits) (best) ((j - 1 ))))) = ((@Zlength Z) (digits))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (digits)))) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (digits)))) -> ((48 <= (Znth p (move_left (digits) (best) ((j - 1 ))) 0)) /\ ((Znth p (move_left (digits) (best) ((j - 1 ))) 0) <= 57))) ”
  &&  “ (i <= (j - 1 )) ”
  &&  “ ((j - 1 ) <= best) ”
  &&  “ ((best - i ) <= start_k_2) ”
  &&  “ (((start_k - (best - j ) ) - 1 ) = (start_k_2 - (best - (j - 1 ) ) )) ”
  &&  “ (0 <= ((start_k - (best - j ) ) - 1 )) ”
  &&  “ (((start_k - (best - j ) ) - 1 ) <= start_k_2) ”
  &&  “ (ReachableFirstMaximum digits i start_k_2 best ) ”
  &&  “ (GreedyProgress digits k digits i start_k_2 ) ”
  &&  “ (GreedySelectionReady digits i start_k_2 ) ”
  &&  “ (GreedyExchangeClosure digits i start_k_2 best ) ”
  &&  emp
).

Definition solver_entail_wit_6 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (cur_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ (((@Zlength Z) (cur_2)) = n) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur_2 0)) /\ ((Znth p cur_2 0) <= 57))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (GreedyProgress digits k cur_2 (i + 1 ) k_2 ) ”
  &&  “ (GreedySelectionReady cur_2 (i + 1 ) k_2 ) ”
  &&  (CharArray.full d (n + 1 ) ((@app Z) (cur_2) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (digits: (@list Z)) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  TT && emp 
|--
  “ (GreedySelectionReady cur (i + 1 ) (start_k - (best - j ) ) ) ”
  &&  “ (GreedyProgress digits k cur (i + 1 ) (start_k - (best - j ) ) ) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (digits: (@list Z)) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (GreedySelectionReady cur (i + 1 ) (start_k - (best - j ) ) )
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (digits: (@list Z)) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (GreedyProgress digits k cur (i + 1 ) (start_k - (best - j ) ) )
.

Definition solver_entail_wit_6_split_goal_3 :=
forall (digits: (@list Z)) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (((@Zlength Z) (cur)) = n)
.

Definition solver_return_wit_1 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 <= k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (cur)) = n)) (PreH9 : ((Znth 0 digits 0) <> 48)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (GreedyProgress digits k cur i k_2 )) (PreH15 : (GreedySelectionReady cur i k_2 )),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (out: (@list Z)) ,
  “ (Spec digits k out ) ”
  &&  (CharArray.full d (n + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (digits: (@list Z)) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 <= k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (cur)) = n)) (PreH9 : ((Znth 0 digits 0) <> 48)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (GreedyProgress digits k cur i k_2 )) (PreH15 : (GreedySelectionReady cur i k_2 )),
  TT && emp 
|--
  “ (Spec digits k cur ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (digits: (@list Z)) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 <= k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (cur)) = n)) (PreH9 : ((Znth 0 digits 0) <> 48)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (GreedyProgress digits k cur i k_2 )) (PreH15 : (GreedySelectionReady cur i k_2 )),
  (Spec digits k cur )
.

Definition solver_return_wit_2 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z)  (PreH1 : (k_2 <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : (0 <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Z) (digits)))) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2 )) (PreH16 : (GreedySelectionReady cur i k_2 )),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (out: (@list Z)) ,
  “ (Spec digits k out ) ”
  &&  (CharArray.full d (n + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (digits: (@list Z)) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z)  (PreH1 : (k_2 <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : (0 <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Z) (digits)))) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2 )) (PreH16 : (GreedySelectionReady cur i k_2 )),
  TT && emp 
|--
  “ (Spec digits k cur ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (digits: (@list Z)) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z)  (PreH1 : (k_2 <= 0)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : (0 <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Z) (digits)))) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2 )) (PreH16 : (GreedySelectionReady cur i k_2 )),
  (Spec digits k cur )
.

Definition solver_partial_solve_wit_1 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : ((j - i ) <= k_2)) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : (0 < k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Z) (digits)))) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((i + 1 ) <= j)) (PreH16 : (j <= n)) (PreH17 : (j <= ((i + k_2 ) + 1 ))) (PreH18 : (i <= best)) (PreH19 : (best < j)) (PreH20 : (FirstMaximumPrefix cur i j best )) (PreH21 : (GreedyProgress digits k cur i k_2 )) (PreH22 : (GreedySelectionReady cur i k_2 )),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((j - i ) <= k_2) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (j <= ((i + k_2 ) + 1 )) ”
  &&  “ (i <= best) ”
  &&  “ (best < j) ”
  &&  “ (FirstMaximumPrefix cur i j best ) ”
  &&  “ (GreedyProgress digits k cur i k_2 ) ”
  &&  “ (GreedySelectionReady cur i k_2 ) ”
  &&  (((d + (j * sizeof(CHAR)))) # Char  |-> (Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i d j 0 (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_2 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (cur: (@list Z)) (k_2: Z) (i: Z) (j: Z) (best: Z)  (PreH1 : ((j - i ) <= k_2)) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : (0 < k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Z) (digits)))) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((i + 1 ) <= j)) (PreH16 : (j <= n)) (PreH17 : (j <= ((i + k_2 ) + 1 ))) (PreH18 : (i <= best)) (PreH19 : (best < j)) (PreH20 : (FirstMaximumPrefix cur i j best )) (PreH21 : (GreedyProgress digits k cur i k_2 )) (PreH22 : (GreedySelectionReady cur i k_2 )),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((j - i ) <= k_2) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 < k_2) ”
  &&  “ (k_2 <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (j <= ((i + k_2 ) + 1 )) ”
  &&  “ (i <= best) ”
  &&  “ (best < j) ”
  &&  “ (FirstMaximumPrefix cur i j best ) ”
  &&  “ (GreedyProgress digits k cur i k_2 ) ”
  &&  “ (GreedySelectionReady cur i k_2 ) ”
  &&  (((d + (best * sizeof(CHAR)))) # Char  |-> (Znth best ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i d best 0 (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_3 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (j > i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 < start_k) ”
  &&  “ (start_k <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ (((@Zlength Z) (before)) = n) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= j) ”
  &&  “ (j <= best) ”
  &&  “ (best < n) ”
  &&  “ ((best - i ) <= start_k) ”
  &&  “ (k_2 = (start_k - (best - j ) )) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= start_k) ”
  &&  “ (ReachableFirstMaximum before i start_k best ) ”
  &&  “ (GreedyProgress digits k before i start_k ) ”
  &&  “ (GreedySelectionReady before i start_k ) ”
  &&  “ (GreedyExchangeClosure before i start_k best ) ”
  &&  “ (cur = (move_left (before) (best) (j))) ”
  &&  (((d + (j * sizeof(CHAR)))) # Char  |-> (Znth j ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i d j 0 (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_4 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (j > i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 < start_k) ”
  &&  “ (start_k <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ (((@Zlength Z) (before)) = n) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= j) ”
  &&  “ (j <= best) ”
  &&  “ (best < n) ”
  &&  “ ((best - i ) <= start_k) ”
  &&  “ (k_2 = (start_k - (best - j ) )) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= start_k) ”
  &&  “ (ReachableFirstMaximum before i start_k best ) ”
  &&  “ (GreedyProgress digits k before i start_k ) ”
  &&  “ (GreedySelectionReady before i start_k ) ”
  &&  “ (GreedyExchangeClosure before i start_k best ) ”
  &&  “ (cur = (move_left (before) (best) (j))) ”
  &&  (((d + ((j - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (j - 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i d (j - 1 ) 0 (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_5 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (CharArray.full d (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (j > i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 < start_k) ”
  &&  “ (start_k <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ (((@Zlength Z) (before)) = n) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= j) ”
  &&  “ (j <= best) ”
  &&  “ (best < n) ”
  &&  “ ((best - i ) <= start_k) ”
  &&  “ (k_2 = (start_k - (best - j ) )) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= start_k) ”
  &&  “ (ReachableFirstMaximum before i start_k best ) ”
  &&  “ (GreedyProgress digits k before i start_k ) ”
  &&  “ (GreedySelectionReady before i start_k ) ”
  &&  “ (GreedyExchangeClosure before i start_k best ) ”
  &&  “ (cur = (move_left (before) (best) (j))) ”
  &&  (((d + (j * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i d j 0 (n + 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_6 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (k: Z) (before: (@list Z)) (cur: (@list Z)) (start_k: Z) (i: Z) (j: Z) (best: Z) (k_2: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : (0 < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Z) (digits)))) (PreH8 : (((@Zlength Z) (before)) = n)) (PreH9 : (((@Zlength Z) (cur)) = n)) (PreH10 : ((Znth 0 digits 0) <> 48)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57)))) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57)))) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57)))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i ) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j ) ))) (PreH21 : (0 <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best )) (PreH24 : (GreedyProgress digits k before i start_k )) (PreH25 : (GreedySelectionReady before i start_k )) (PreH26 : (GreedyExchangeClosure before i start_k best )) (PreH27 : (cur = (move_left (before) (best) (j)))),
  (CharArray.full d (n + 1 ) ((@replace_Znth Z) (j) ((Znth (j - 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (j > i) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 19) ”
  &&  “ (0 < start_k) ”
  &&  “ (start_k <= k) ”
  &&  “ (k <= 100) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ (((@Zlength Z) (before)) = n) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  “ ((Znth 0 digits 0) <> 48) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p digits 0)) /\ ((Znth p digits 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p before 0)) /\ ((Znth p before 0) <= 57))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> ((48 <= (Znth p cur 0)) /\ ((Znth p cur 0) <= 57))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= j) ”
  &&  “ (j <= best) ”
  &&  “ (best < n) ”
  &&  “ ((best - i ) <= start_k) ”
  &&  “ (k_2 = (start_k - (best - j ) )) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= start_k) ”
  &&  “ (ReachableFirstMaximum before i start_k best ) ”
  &&  “ (GreedyProgress digits k before i start_k ) ”
  &&  “ (GreedySelectionReady before i start_k ) ”
  &&  “ (GreedyExchangeClosure before i start_k best ) ”
  &&  “ (cur = (move_left (before) (best) (j))) ”
  &&  (((d + ((j - 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i d (j - 1 ) 0 (n + 1 ) ((@replace_Znth Z) (j) ((Znth (j - 1 ) ((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))) 0)) (((@app Z) (cur) (((@cons Z) (0) ((@nil Z))))))) )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.

End VC_Correct.
