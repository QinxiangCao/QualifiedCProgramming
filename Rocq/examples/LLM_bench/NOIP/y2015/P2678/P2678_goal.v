From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2015.P2678 Require Import P2678_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2015.P2678 Require Import P2678_c_program_spec.
Import P2678_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_lib.
Local Open Scope sac_scope.

(*----- Function feasible -----*)

Definition feasible_safety_wit_1 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= budget)) (PreH4 : (budget <= n)) (PreH5 : (0 <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : (mono_inc rocks )) (PreH10 : ((@Forall Z) (Z.le (0)) rocks )) (PreH11 : ((@Forall Z) (Z.ge (1000000000)) rocks )),
  ((( &( "last" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_safety_wit_2 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= budget)) (PreH4 : (budget <= n)) (PreH5 : (0 <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : (mono_inc rocks )) (PreH10 : ((@Forall Z) (Z.le (0)) rocks )) (PreH11 : ((@Forall Z) (Z.ge (1000000000)) rocks )),
  ((( &( "removed" ) )) # Int  |->_)
  **  ((( &( "last" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_safety_wit_3 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= budget)) (PreH4 : (budget <= n)) (PreH5 : (0 <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : (mono_inc rocks )) (PreH10 : ((@Forall Z) (Z.le (0)) rocks )) (PreH11 : ((@Forall Z) (Z.ge (1000000000)) rocks )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "removed" ) )) # Int  |-> 0)
  **  ((( &( "last" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_4 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= budget)) (PreH4 : (budget <= n)) (PreH5 : (0 <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : (mono_inc rocks )) (PreH10 : ((@Forall Z) (Z.le (0)) rocks )) (PreH11 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 2 ))) (PreH14 : (0 <= removed)) (PreH15 : (removed < i)) (PreH16 : (0 <= last)) (PreH17 : (last <= 1000000000)) (PreH18 : (EarliestLongestChain rocks distance i last removed )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "removed" ) )) # Int  |-> removed)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition feasible_safety_wit_5 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= budget)) (PreH4 : (budget <= n)) (PreH5 : (0 <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : (mono_inc rocks )) (PreH10 : ((@Forall Z) (Z.le (0)) rocks )) (PreH11 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 2 ))) (PreH14 : (0 <= removed)) (PreH15 : (removed < i)) (PreH16 : (0 <= last)) (PreH17 : (last <= 1000000000)) (PreH18 : (EarliestLongestChain rocks distance i last removed )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "removed" ) )) # Int  |-> removed)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_6 :=
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (i <= (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (0 <= distance)) (PreH7 : (distance <= 1000000000)) (PreH8 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH9 : ((Znth 0 rocks 0) = 0)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 2 ))) (PreH15 : (0 <= removed)) (PreH16 : (removed < i)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1000000000)) (PreH19 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "removed" ) )) # Int  |-> removed)
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ (((Znth i rocks 0) - last ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i rocks 0) - last )) ”
) \/
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (i <= (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (0 <= distance)) (PreH7 : (distance <= 1000000000)) (PreH8 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH9 : ((Znth 0 rocks 0) = 0)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 2 ))) (PreH15 : (0 <= removed)) (PreH16 : (removed < i)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1000000000)) (PreH19 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "removed" ) )) # Int  |-> removed)
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ (((Znth i rocks 0) - last ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i rocks 0) - last )) ”
).

Definition feasible_safety_wit_6_split_goal_1 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (i <= (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (0 <= distance)) (PreH7 : (distance <= 1000000000)) (PreH8 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH9 : ((Znth 0 rocks 0) = 0)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 2 ))) (PreH15 : (0 <= removed)) (PreH16 : (removed < i)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1000000000)) (PreH19 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "removed" ) )) # Int  |-> removed)
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ (((Znth i rocks 0) - last ) <= INT_MAX) ”
.

Definition feasible_safety_wit_6_split_goal_2 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (i <= (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (0 <= distance)) (PreH7 : (distance <= 1000000000)) (PreH8 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH9 : ((Znth 0 rocks 0) = 0)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 2 ))) (PreH15 : (0 <= removed)) (PreH16 : (removed < i)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1000000000)) (PreH19 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "removed" ) )) # Int  |-> removed)
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ ((INT_MIN) <= ((Znth i rocks 0) - last )) ”
.

Definition feasible_safety_wit_7 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (((Znth i rocks 0) - last ) < distance)) (PreH2 : (i <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "removed" ) )) # Int  |-> removed)
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ ((removed + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (removed + 1 )) ”
.

Definition feasible_safety_wit_8 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (((Znth i rocks 0) - last ) < distance)) (PreH2 : (i <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "removed" ) )) # Int  |-> removed)
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_9 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (((Znth i rocks 0) - last ) < distance)) (PreH2 : (i <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "removed" ) )) # Int  |-> (removed + 1 ))
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition feasible_safety_wit_10 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (((Znth i rocks 0) - last ) < distance)) (PreH2 : (i <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "removed" ) )) # Int  |-> (removed + 1 ))
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_11 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (((Znth i rocks 0) - last ) >= distance)) (PreH2 : (i <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "removed" ) )) # Int  |-> removed)
  **  ((( &( "last" ) )) # Int  |-> (Znth i rocks 0))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition feasible_safety_wit_12 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (((Znth i rocks 0) - last ) >= distance)) (PreH2 : (i <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "distance" ) )) # Int  |-> distance)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "removed" ) )) # Int  |-> removed)
  **  ((( &( "last" ) )) # Int  |-> (Znth i rocks 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_entail_wit_1 :=
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= budget)) (PreH4 : (budget <= n)) (PreH5 : (0 <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : (mono_inc rocks )) (PreH10 : ((@Forall Z) (Z.le (0)) rocks )) (PreH11 : ((@Forall Z) (Z.ge (1000000000)) rocks )),
  (IntArray.full a (n + 2 ) rocks )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (0 <= distance) ”
  &&  “ (distance <= 1000000000) ”
  &&  “ (distance <= (Znth (n + 1 ) rocks 0)) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 2 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (EarliestLongestChain rocks distance 1 0 0 ) ”
  &&  (IntArray.full a (n + 2 ) rocks )
) \/
(
forall (rocks: (@list Z)) (n: Z) (distance: Z) (budget: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= budget)) (PreH4 : (budget <= n)) (PreH5 : (0 <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : (mono_inc rocks )) (PreH10 : ((@Forall Z) (Z.le (0)) rocks )) (PreH11 : ((@Forall Z) (Z.ge (1000000000)) rocks )),
  TT && emp 
|--
  “ (EarliestLongestChain rocks distance 1 0 0 ) ”
  &&  emp
).

Definition feasible_entail_wit_1_split_goal_1 :=
forall (rocks: (@list Z)) (n: Z) (distance: Z) (budget: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= budget)) (PreH4 : (budget <= n)) (PreH5 : (0 <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : (mono_inc rocks )) (PreH10 : ((@Forall Z) (Z.le (0)) rocks )) (PreH11 : ((@Forall Z) (Z.ge (1000000000)) rocks )),
  (EarliestLongestChain rocks distance 1 0 0 )
.

Definition feasible_entail_wit_2_1 :=
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (((Znth i rocks 0) - last ) < distance)) (PreH2 : (i <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (0 <= distance) ”
  &&  “ (distance <= 1000000000) ”
  &&  “ (distance <= (Znth (n + 1 ) rocks 0)) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 2 )) ”
  &&  “ (0 <= (removed + 1 )) ”
  &&  “ ((removed + 1 ) < (i + 1 )) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1000000000) ”
  &&  “ (EarliestLongestChain rocks distance (i + 1 ) last (removed + 1 ) ) ”
  &&  (IntArray.full a (n + 2 ) rocks )
) \/
(
forall (rocks: (@list Z)) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (((Znth i rocks 0) - last ) < distance)) (PreH2 : (i <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  TT && emp 
|--
  “ (EarliestLongestChain rocks distance (i + 1 ) last (removed + 1 ) ) ”
  &&  emp
).

Definition feasible_entail_wit_2_1_split_goal_1 :=
forall (rocks: (@list Z)) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (((Znth i rocks 0) - last ) < distance)) (PreH2 : (i <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  (EarliestLongestChain rocks distance (i + 1 ) last (removed + 1 ) )
.

Definition feasible_entail_wit_2_2 :=
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (((Znth i rocks 0) - last ) >= distance)) (PreH2 : (i <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (0 <= distance) ”
  &&  “ (distance <= 1000000000) ”
  &&  “ (distance <= (Znth (n + 1 ) rocks 0)) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 2 )) ”
  &&  “ (0 <= removed) ”
  &&  “ (removed < (i + 1 )) ”
  &&  “ (0 <= (Znth i rocks 0)) ”
  &&  “ ((Znth i rocks 0) <= 1000000000) ”
  &&  “ (EarliestLongestChain rocks distance (i + 1 ) (Znth i rocks 0) removed ) ”
  &&  (IntArray.full a (n + 2 ) rocks )
) \/
(
forall (rocks: (@list Z)) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (((Znth i rocks 0) - last ) >= distance)) (PreH2 : (i <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  TT && emp 
|--
  “ (EarliestLongestChain rocks distance (i + 1 ) (Znth i rocks 0) removed ) ”
  &&  “ ((Znth i rocks 0) <= 1000000000) ”
  &&  emp
).

Definition feasible_entail_wit_2_2_split_goal_1 :=
forall (rocks: (@list Z)) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (((Znth i rocks 0) - last ) >= distance)) (PreH2 : (i <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  (EarliestLongestChain rocks distance (i + 1 ) (Znth i rocks 0) removed )
.

Definition feasible_entail_wit_2_2_split_goal_2 :=
forall (rocks: (@list Z)) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (((Znth i rocks 0) - last ) >= distance)) (PreH2 : (i <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  ((Znth i rocks 0) <= 1000000000)
.

Definition feasible_return_wit_1 :=
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (removed > budget)) (PreH2 : (i > (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
|--
  “ (0 = 0) ”
  &&  “ ~((CanJump rocks budget distance )) ”
  &&  (IntArray.full a (n + 2 ) rocks )
) \/
(
forall (rocks: (@list Z)) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (removed > budget)) (PreH2 : (i > (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  TT && emp 
|--
  “ ~((CanJump rocks budget distance )) ”
  &&  emp
).

Definition feasible_return_wit_1_split_goal_1 :=
forall (rocks: (@list Z)) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (removed > budget)) (PreH2 : (i > (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  ~((CanJump rocks budget distance ))
.

Definition feasible_return_wit_2 :=
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (removed <= budget)) (PreH2 : (i > (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
|--
  “ (1 <> 0) ”
  &&  “ (CanJump rocks budget distance ) ”
  &&  (IntArray.full a (n + 2 ) rocks )
) \/
(
forall (rocks: (@list Z)) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (removed <= budget)) (PreH2 : (i > (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  TT && emp 
|--
  “ (CanJump rocks budget distance ) ”
  &&  emp
).

Definition feasible_return_wit_2_split_goal_1 :=
forall (rocks: (@list Z)) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (removed <= budget)) (PreH2 : (i > (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  (CanJump rocks budget distance )
.

Definition feasible_partial_solve_wit_1 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (i <= (n + 1 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (0 <= distance)) (PreH7 : (distance <= 1000000000)) (PreH8 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH9 : ((Znth 0 rocks 0) = 0)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 2 ))) (PreH15 : (0 <= removed)) (PreH16 : (removed < i)) (PreH17 : (0 <= last)) (PreH18 : (last <= 1000000000)) (PreH19 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
|--
  “ (i <= (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (0 <= distance) ”
  &&  “ (distance <= 1000000000) ”
  &&  “ (distance <= (Znth (n + 1 ) rocks 0)) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 2 )) ”
  &&  “ (0 <= removed) ”
  &&  “ (removed < i) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1000000000) ”
  &&  “ (EarliestLongestChain rocks distance i last removed ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i rocks 0))
  **  (IntArray.missing_i a i 0 (n + 2 ) rocks )
.

Definition feasible_partial_solve_wit_2 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (distance: Z) (budget: Z) (i: Z) (removed: Z) (last: Z)  (PreH1 : (((Znth i rocks 0) - last ) >= distance)) (PreH2 : (i <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= budget)) (PreH6 : (budget <= n)) (PreH7 : (0 <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1 ) rocks 0))) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : (mono_inc rocks )) (PreH12 : ((@Forall Z) (Z.le (0)) rocks )) (PreH13 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2 ))) (PreH16 : (0 <= removed)) (PreH17 : (removed < i)) (PreH18 : (0 <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed )),
  (IntArray.full a (n + 2 ) rocks )
|--
  “ (((Znth i rocks 0) - last ) >= distance) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (0 <= distance) ”
  &&  “ (distance <= 1000000000) ”
  &&  “ (distance <= (Znth (n + 1 ) rocks 0)) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 2 )) ”
  &&  “ (0 <= removed) ”
  &&  “ (removed < i) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1000000000) ”
  &&  “ (EarliestLongestChain rocks distance i last removed ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i rocks 0))
  **  (IntArray.missing_i a i 0 (n + 2 ) rocks )
.

(*----- Function P2678 -----*)

Definition P2678_safety_wit_1 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= budget)) (PreH4 : (budget <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : ((Znth 0 rocks 0) = 0)) (PreH8 : ((Znth (n + 1 ) rocks 0) = length)) (PreH9 : (mono_inc rocks )) (PreH10 : ((@Forall Z) (Z.le (0)) rocks )) (PreH11 : ((@Forall Z) (Z.ge (1000000000)) rocks )),
  ((( &( "lo" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P2678_safety_wit_2 :=
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : ((Znth (n + 1 ) rocks 0) = length)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (0 <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
) \/
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : ((Znth (n + 1 ) rocks 0) = length)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (0 <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
).

Definition P2678_safety_wit_2_split_goal_1 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : ((Znth (n + 1 ) rocks 0) = length)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (0 <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition P2678_safety_wit_2_split_goal_2 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : ((Znth (n + 1 ) rocks 0) = length)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (0 <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
.

Definition P2678_safety_wit_3 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : ((Znth (n + 1 ) rocks 0) = length)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (0 <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ ((((hi - lo ) + 1 ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition P2678_safety_wit_4 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : ((Znth (n + 1 ) rocks 0) = length)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (0 <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ (((hi - lo ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((hi - lo ) + 1 )) ”
.

Definition P2678_safety_wit_5 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : ((Znth (n + 1 ) rocks 0) = length)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (0 <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ ((hi - lo ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (hi - lo )) ”
.

Definition P2678_safety_wit_6 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : ((Znth (n + 1 ) rocks 0) = length)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (0 <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2678_safety_wit_7 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : ((Znth (n + 1 ) rocks 0) = length)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (0 <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition P2678_safety_wit_8 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) )) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval = 0)),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ False ”
.

Definition P2678_safety_wit_9 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval <> 0)),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ False ”
.

Definition P2678_safety_wit_10 :=
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval = 0)),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
) \/
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval = 0)),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
).

Definition P2678_safety_wit_10_split_goal_1 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval = 0)),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT_MAX) ”
.

Definition P2678_safety_wit_10_split_goal_2 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval = 0)),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ ((INT_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
.

Definition P2678_safety_wit_11 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval = 0)),
  (IntArray.full a (n + 2 ) rocks )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P2678_entail_wit_1 :=
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= budget)) (PreH4 : (budget <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : ((Znth 0 rocks 0) = 0)) (PreH8 : ((Znth (n + 1 ) rocks 0) = length)) (PreH9 : (mono_inc rocks )) (PreH10 : ((@Forall Z) (Z.le (0)) rocks )) (PreH11 : ((@Forall Z) (Z.ge (1000000000)) rocks )),
  (IntArray.full a (n + 2 ) rocks )
|--
  EX (answer: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ ((Znth (n + 1 ) rocks 0) = length) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= length) ”
  &&  “ (length <= length) ”
  &&  “ (JumpOptimum rocks budget answer ) ”
  &&  (IntArray.full a (n + 2 ) rocks )
) \/
(
forall (rocks: (@list Z)) (n: Z) (budget: Z) (length: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= budget)) (PreH4 : (budget <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : ((Znth 0 rocks 0) = 0)) (PreH8 : ((Znth (n + 1 ) rocks 0) = length)) (PreH9 : (mono_inc rocks )) (PreH10 : ((@Forall Z) (Z.le (0)) rocks )) (PreH11 : ((@Forall Z) (Z.ge (1000000000)) rocks )),
  TT && emp 
|--
  EX (answer: Z) ,
  “ (0 <= 0) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (Znth (n + 1 ) rocks 0)) ”
  &&  “ ((Znth (n + 1 ) rocks 0) <= (Znth (n + 1 ) rocks 0)) ”
  &&  “ (JumpOptimum rocks budget answer ) ”
  &&  emp
).

Definition P2678_entail_wit_2_1 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval = 0)),
  (IntArray.full a (n + 2 ) rocks )
|--
  “ (retval = 0) ”
  &&  “ ~((CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) )) ”
  &&  “ (lo < hi) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ ((Znth (n + 1 ) rocks 0) = length) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= answer) ”
  &&  “ (answer <= hi) ”
  &&  “ (hi <= length) ”
  &&  “ (JumpOptimum rocks budget answer ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full a (n + 2 ) rocks )
.

Definition P2678_entail_wit_2_2 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) )) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval = 0)),
  (IntArray.full a (n + 2 ) rocks )
|--
  “ (retval = 0) ”
  &&  “ ~((CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) )) ”
  &&  “ (lo < hi) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ ((Znth (n + 1 ) rocks 0) = length) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= answer) ”
  &&  “ (answer <= hi) ”
  &&  “ (hi <= length) ”
  &&  “ (JumpOptimum rocks budget answer ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full a (n + 2 ) rocks )
.

Definition P2678_entail_wit_3_1 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval <> 0)),
  (IntArray.full a (n + 2 ) rocks )
|--
  “ (retval <> 0) ”
  &&  “ (CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ) ”
  &&  “ (lo < hi) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ ((Znth (n + 1 ) rocks 0) = length) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= answer) ”
  &&  “ (answer <= hi) ”
  &&  “ (hi <= length) ”
  &&  “ (JumpOptimum rocks budget answer ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full a (n + 2 ) rocks )
.

Definition P2678_entail_wit_3_2 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) )) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval <> 0)),
  (IntArray.full a (n + 2 ) rocks )
|--
  “ (retval <> 0) ”
  &&  “ (CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ) ”
  &&  “ (lo < hi) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ ((Znth (n + 1 ) rocks 0) = length) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= answer) ”
  &&  “ (answer <= hi) ”
  &&  “ (hi <= length) ”
  &&  “ (JumpOptimum rocks budget answer ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full a (n + 2 ) rocks )
.

Definition P2678_entail_wit_4_1 :=
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) )) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval <> 0)),
  (IntArray.full a (n + 2 ) rocks )
|--
  EX (answer_2: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ ((Znth (n + 1 ) rocks 0) = length) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= answer_2) ”
  &&  “ (answer_2 <= hi) ”
  &&  “ (hi <= length) ”
  &&  “ (JumpOptimum rocks budget answer_2 ) ”
  &&  (IntArray.full a (n + 2 ) rocks )
) \/
(
forall (rocks: (@list Z)) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) )) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval <> 0)),
  TT && emp 
|--
  EX (answer_2: Z) ,
  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= answer_2) ”
  &&  “ (answer_2 <= hi) ”
  &&  “ (JumpOptimum rocks budget answer_2 ) ”
  &&  emp
).

Definition P2678_entail_wit_4_2 :=
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval = 0)),
  (IntArray.full a (n + 2 ) rocks )
|--
  EX (answer_2: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ ((Znth (n + 1 ) rocks 0) = length) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= answer_2) ”
  &&  “ (answer_2 <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= length) ”
  &&  “ (JumpOptimum rocks budget answer_2 ) ”
  &&  (IntArray.full a (n + 2 ) rocks )
) \/
(
forall (rocks: (@list Z)) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanJump rocks budget (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH3 : (lo < hi)) (PreH4 : (0 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth 0 rocks 0) = 0)) (PreH11 : ((Znth (n + 1 ) rocks 0) = length)) (PreH12 : (mono_inc rocks )) (PreH13 : ((@Forall Z) (Z.le (0)) rocks )) (PreH14 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH15 : (0 <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer )) (PreH20 : (retval = 0)),
  TT && emp 
|--
  EX (answer_2: Z) ,
  “ (lo <= answer_2) ”
  &&  “ (answer_2 <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= (Znth (n + 1 ) rocks 0)) ”
  &&  “ (JumpOptimum rocks budget answer_2 ) ”
  &&  emp
).

Definition P2678_return_wit_1 :=
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : ((Znth (n + 1 ) rocks 0) = length)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (0 <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer )),
  (IntArray.full a (n + 2 ) rocks )
|--
  “ (JumpOptimum rocks budget lo ) ”
  &&  (IntArray.full a (n + 2 ) rocks )
) \/
(
forall (rocks: (@list Z)) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : ((Znth (n + 1 ) rocks 0) = length)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (0 <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer )),
  TT && emp 
|--
  “ (JumpOptimum rocks budget lo ) ”
  &&  emp
).

Definition P2678_return_wit_1_split_goal_1 :=
forall (rocks: (@list Z)) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : ((Znth (n + 1 ) rocks 0) = length)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (0 <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer )),
  (JumpOptimum rocks budget lo )
.

Definition P2678_partial_solve_wit_1_pure :=
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : ((Znth (n + 1 ) rocks 0) = length)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (0 <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer )),
  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= length) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 1000000000) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
) \/
(
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (length <= INT_MAX)) (PreH4 : (budget <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (length >= INT_MIN)) (PreH10 : (budget >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT_MIN)) (PreH13 : (lo < hi)) (PreH14 : (0 <= n)) (PreH15 : (n <= 50000)) (PreH16 : (0 <= budget)) (PreH17 : (budget <= n)) (PreH18 : (1 <= length)) (PreH19 : (length <= 1000000000)) (PreH20 : ((Znth 0 rocks 0) = 0)) (PreH21 : ((Znth (n + 1 ) rocks 0) = length)) (PreH22 : (mono_inc rocks )) (PreH23 : ((@Forall Z) (Z.le (0)) rocks )) (PreH24 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH25 : (0 <= lo)) (PreH26 : (lo <= answer)) (PreH27 : (answer <= hi)) (PreH28 : (hi <= length)) (PreH29 : (JumpOptimum rocks budget answer )),
  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 1000000000) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= length) ”
).

Definition P2678_partial_solve_wit_1_pure_split_goal_1 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (length <= INT_MAX)) (PreH4 : (budget <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (length >= INT_MIN)) (PreH10 : (budget >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT_MIN)) (PreH13 : (lo < hi)) (PreH14 : (0 <= n)) (PreH15 : (n <= 50000)) (PreH16 : (0 <= budget)) (PreH17 : (budget <= n)) (PreH18 : (1 <= length)) (PreH19 : (length <= 1000000000)) (PreH20 : ((Znth 0 rocks 0) = 0)) (PreH21 : ((Znth (n + 1 ) rocks 0) = length)) (PreH22 : (mono_inc rocks )) (PreH23 : ((@Forall Z) (Z.le (0)) rocks )) (PreH24 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH25 : (0 <= lo)) (PreH26 : (lo <= answer)) (PreH27 : (answer <= hi)) (PreH28 : (hi <= length)) (PreH29 : (JumpOptimum rocks budget answer )),
  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
.

Definition P2678_partial_solve_wit_1_pure_split_goal_2 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (length <= INT_MAX)) (PreH4 : (budget <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (length >= INT_MIN)) (PreH10 : (budget >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT_MIN)) (PreH13 : (lo < hi)) (PreH14 : (0 <= n)) (PreH15 : (n <= 50000)) (PreH16 : (0 <= budget)) (PreH17 : (budget <= n)) (PreH18 : (1 <= length)) (PreH19 : (length <= 1000000000)) (PreH20 : ((Znth 0 rocks 0) = 0)) (PreH21 : ((Znth (n + 1 ) rocks 0) = length)) (PreH22 : (mono_inc rocks )) (PreH23 : ((@Forall Z) (Z.le (0)) rocks )) (PreH24 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH25 : (0 <= lo)) (PreH26 : (lo <= answer)) (PreH27 : (answer <= hi)) (PreH28 : (hi <= length)) (PreH29 : (JumpOptimum rocks budget answer )),
  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 1000000000) ”
.

Definition P2678_partial_solve_wit_1_pure_split_goal_3 :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (length <= INT_MAX)) (PreH4 : (budget <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (length >= INT_MIN)) (PreH10 : (budget >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT_MIN)) (PreH13 : (lo < hi)) (PreH14 : (0 <= n)) (PreH15 : (n <= 50000)) (PreH16 : (0 <= budget)) (PreH17 : (budget <= n)) (PreH18 : (1 <= length)) (PreH19 : (length <= 1000000000)) (PreH20 : ((Znth 0 rocks 0) = 0)) (PreH21 : ((Znth (n + 1 ) rocks 0) = length)) (PreH22 : (mono_inc rocks )) (PreH23 : ((@Forall Z) (Z.le (0)) rocks )) (PreH24 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH25 : (0 <= lo)) (PreH26 : (lo <= answer)) (PreH27 : (answer <= hi)) (PreH28 : (hi <= length)) (PreH29 : (JumpOptimum rocks budget answer )),
  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "budget" ) )) # Int  |-> budget)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full a (n + 2 ) rocks )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= length) ”
.

Definition P2678_partial_solve_wit_1_aux :=
forall (rocks: (@list Z)) (a: Z) (n: Z) (budget: Z) (length: Z) (answer: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth 0 rocks 0) = 0)) (PreH9 : ((Znth (n + 1 ) rocks 0) = length)) (PreH10 : (mono_inc rocks )) (PreH11 : ((@Forall Z) (Z.le (0)) rocks )) (PreH12 : ((@Forall Z) (Z.ge (1000000000)) rocks )) (PreH13 : (0 <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer )),
  (IntArray.full a (n + 2 ) rocks )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 1000000000) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= (Znth (n + 1 ) rocks 0)) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  “ (lo < hi) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= budget) ”
  &&  “ (budget <= n) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ ((Znth 0 rocks 0) = 0) ”
  &&  “ ((Znth (n + 1 ) rocks 0) = length) ”
  &&  “ (mono_inc rocks ) ”
  &&  “ ((@Forall Z) (Z.le (0)) rocks ) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) rocks ) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= answer) ”
  &&  “ (answer <= hi) ”
  &&  “ (hi <= length) ”
  &&  “ (JumpOptimum rocks budget answer ) ”
  &&  (IntArray.full a (n + 2 ) rocks )
.

Definition P2678_partial_solve_wit_1 := P2678_partial_solve_wit_1_pure -> P2678_partial_solve_wit_1_aux.

Module Type VC_Correct.


Axiom proof_of_feasible_safety_wit_1 : feasible_safety_wit_1.
Axiom proof_of_feasible_safety_wit_2 : feasible_safety_wit_2.
Axiom proof_of_feasible_safety_wit_3 : feasible_safety_wit_3.
Axiom proof_of_feasible_safety_wit_4 : feasible_safety_wit_4.
Axiom proof_of_feasible_safety_wit_5 : feasible_safety_wit_5.
Axiom proof_of_feasible_safety_wit_6 : feasible_safety_wit_6.
Axiom proof_of_feasible_safety_wit_7 : feasible_safety_wit_7.
Axiom proof_of_feasible_safety_wit_8 : feasible_safety_wit_8.
Axiom proof_of_feasible_safety_wit_9 : feasible_safety_wit_9.
Axiom proof_of_feasible_safety_wit_10 : feasible_safety_wit_10.
Axiom proof_of_feasible_safety_wit_11 : feasible_safety_wit_11.
Axiom proof_of_feasible_safety_wit_12 : feasible_safety_wit_12.
Axiom proof_of_feasible_entail_wit_1 : feasible_entail_wit_1.
Axiom proof_of_feasible_entail_wit_2_1 : feasible_entail_wit_2_1.
Axiom proof_of_feasible_entail_wit_2_2 : feasible_entail_wit_2_2.
Axiom proof_of_feasible_return_wit_1 : feasible_return_wit_1.
Axiom proof_of_feasible_return_wit_2 : feasible_return_wit_2.
Axiom proof_of_feasible_partial_solve_wit_1 : feasible_partial_solve_wit_1.
Axiom proof_of_feasible_partial_solve_wit_2 : feasible_partial_solve_wit_2.
Axiom proof_of_P2678_safety_wit_1 : P2678_safety_wit_1.
Axiom proof_of_P2678_safety_wit_2 : P2678_safety_wit_2.
Axiom proof_of_P2678_safety_wit_3 : P2678_safety_wit_3.
Axiom proof_of_P2678_safety_wit_4 : P2678_safety_wit_4.
Axiom proof_of_P2678_safety_wit_5 : P2678_safety_wit_5.
Axiom proof_of_P2678_safety_wit_6 : P2678_safety_wit_6.
Axiom proof_of_P2678_safety_wit_7 : P2678_safety_wit_7.
Axiom proof_of_P2678_safety_wit_8 : P2678_safety_wit_8.
Axiom proof_of_P2678_safety_wit_9 : P2678_safety_wit_9.
Axiom proof_of_P2678_safety_wit_10 : P2678_safety_wit_10.
Axiom proof_of_P2678_safety_wit_11 : P2678_safety_wit_11.
Axiom proof_of_P2678_entail_wit_1 : P2678_entail_wit_1.
Axiom proof_of_P2678_entail_wit_2_1 : P2678_entail_wit_2_1.
Axiom proof_of_P2678_entail_wit_2_2 : P2678_entail_wit_2_2.
Axiom proof_of_P2678_entail_wit_3_1 : P2678_entail_wit_3_1.
Axiom proof_of_P2678_entail_wit_3_2 : P2678_entail_wit_3_2.
Axiom proof_of_P2678_entail_wit_4_1 : P2678_entail_wit_4_1.
Axiom proof_of_P2678_entail_wit_4_2 : P2678_entail_wit_4_2.
Axiom proof_of_P2678_return_wit_1 : P2678_return_wit_1.
Axiom proof_of_P2678_partial_solve_wit_1_pure : P2678_partial_solve_wit_1_pure.
Axiom proof_of_P2678_partial_solve_wit_1 : P2678_partial_solve_wit_1.

End VC_Correct.
