From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (groups_data: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as groups), ((_ as n), (_ as capacity))) =>
  (“ (1 <= ((@Zlength Z) (groups_data))) ”
  &&  “ (((@Zlength Z) (groups_data)) <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth i groups_data 0)) /\ ((Znth i groups_data 0) <= capacity))) ”
  &&  “ (n = ((@Zlength Z) (groups_data))) ”
  &&  (IntArray.full groups n groups_data )))
  (fun '((_ as groups), ((_ as n), (_ as capacity))) retval =>
  (“ (Spec capacity groups_data retval ) ”
  &&  (IntArray.full groups n groups_data )))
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
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z)  (PreH1 : (1 <= ((@Zlength Z) (groups_data)))) (PreH2 : (((@Zlength Z) (groups_data)) <= 100)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth i groups_data 0)) /\ ((Znth i groups_data 0) <= capacity)))) (PreH6 : (n = ((@Zlength Z) (groups_data)))),
  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "buses" ) )) # Int  |-> 1)
  **  ((( &( "groups" ) )) # Ptr  |-> groups)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.full groups n groups_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z)  (PreH1 : (1 <= ((@Zlength Z) (groups_data)))) (PreH2 : (((@Zlength Z) (groups_data)) <= 100)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth i groups_data 0)) /\ ((Znth i groups_data 0) <= capacity)))) (PreH6 : (n = ((@Zlength Z) (groups_data)))),
  ((( &( "buses" ) )) # Int  |->_)
  **  ((( &( "groups" ) )) # Ptr  |-> groups)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.full groups n groups_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z)  (PreH1 : (1 <= ((@Zlength Z) (groups_data)))) (PreH2 : (((@Zlength Z) (groups_data)) <= 100)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth i groups_data 0)) /\ ((Znth i groups_data 0) <= capacity)))) (PreH6 : (n = ((@Zlength Z) (groups_data)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "used" ) )) # Int  |-> 0)
  **  ((( &( "buses" ) )) # Int  |-> 1)
  **  ((( &( "groups" ) )) # Ptr  |-> groups)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray.full groups n groups_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Z) (groups_data)))) (PreH3 : (((@Zlength Z) (groups_data)) <= 100)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH7 : (n = ((@Zlength Z) (groups_data)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= buses)) (PreH11 : (buses <= (i + 1 ))) (PreH12 : (0 <= used)) (PreH13 : (used <= capacity)) (PreH14 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
  **  ((( &( "groups" ) )) # Ptr  |-> groups)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buses" ) )) # Int  |-> buses)
  **  ((( &( "used" ) )) # Int  |-> used)
|--
  “ ((used + (Znth i groups_data 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (used + (Znth i groups_data 0) )) ”
.

Definition solver_safety_wit_5 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
  **  ((( &( "groups" ) )) # Ptr  |-> groups)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buses" ) )) # Int  |-> buses)
  **  ((( &( "used" ) )) # Int  |-> used)
|--
  “ ((buses + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (buses + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
  **  ((( &( "groups" ) )) # Ptr  |-> groups)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buses" ) )) # Int  |-> buses)
  **  ((( &( "used" ) )) # Int  |-> used)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
  **  ((( &( "groups" ) )) # Ptr  |-> groups)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buses" ) )) # Int  |-> (buses + 1 ))
  **  ((( &( "used" ) )) # Int  |-> used)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
  **  ((( &( "groups" ) )) # Ptr  |-> groups)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buses" ) )) # Int  |-> (buses + 1 ))
  **  ((( &( "used" ) )) # Int  |-> 0)
|--
  “ ((0 + (Znth i groups_data 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + (Znth i groups_data 0) )) ”
.

Definition solver_safety_wit_9 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) <= capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
  **  ((( &( "groups" ) )) # Ptr  |-> groups)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buses" ) )) # Int  |-> buses)
  **  ((( &( "used" ) )) # Int  |-> used)
|--
  “ ((used + (Znth i groups_data 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (used + (Znth i groups_data 0) )) ”
.

Definition solver_safety_wit_10 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
  **  ((( &( "groups" ) )) # Ptr  |-> groups)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buses" ) )) # Int  |-> (buses + 1 ))
  **  ((( &( "used" ) )) # Int  |-> (0 + (Znth i groups_data 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
  **  ((( &( "groups" ) )) # Ptr  |-> groups)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buses" ) )) # Int  |-> (buses + 1 ))
  **  ((( &( "used" ) )) # Int  |-> (0 + (Znth i groups_data 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) <= capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
  **  ((( &( "groups" ) )) # Ptr  |-> groups)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buses" ) )) # Int  |-> buses)
  **  ((( &( "used" ) )) # Int  |-> (used + (Znth i groups_data 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) <= capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
  **  ((( &( "groups" ) )) # Ptr  |-> groups)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "buses" ) )) # Int  |-> buses)
  **  ((( &( "used" ) )) # Int  |-> (used + (Znth i groups_data 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z)  (PreH1 : (1 <= ((@Zlength Z) (groups_data)))) (PreH2 : (((@Zlength Z) (groups_data)) <= 100)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth i groups_data 0)) /\ ((Znth i groups_data 0) <= capacity)))) (PreH6 : (n = ((@Zlength Z) (groups_data)))),
  (IntArray.full groups n groups_data )
|--
  “ (1 <= ((@Zlength Z) (groups_data))) ”
  &&  “ (((@Zlength Z) (groups_data)) <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity))) ”
  &&  “ (n = ((@Zlength Z) (groups_data))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (0 + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= capacity) ”
  &&  “ (GreedyPrefixState ((@sublist Z) (0) (0) (groups_data)) capacity 1 0 ) ”
  &&  (IntArray.full groups n groups_data )
) \/
(
forall (groups_data: (@list Z)) (n: Z) (capacity: Z)  (PreH1 : (1 <= ((@Zlength Z) (groups_data)))) (PreH2 : (((@Zlength Z) (groups_data)) <= 100)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth i groups_data 0)) /\ ((Znth i groups_data 0) <= capacity)))) (PreH6 : (n = ((@Zlength Z) (groups_data)))),
  TT && emp 
|--
  “ (GreedyPrefixState ((@sublist Z) (0) (0) (groups_data)) capacity 1 0 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (groups_data: (@list Z)) (n: Z) (capacity: Z)  (PreH1 : (1 <= ((@Zlength Z) (groups_data)))) (PreH2 : (((@Zlength Z) (groups_data)) <= 100)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth i groups_data 0)) /\ ((Znth i groups_data 0) <= capacity)))) (PreH6 : (n = ((@Zlength Z) (groups_data)))),
  (GreedyPrefixState ((@sublist Z) (0) (0) (groups_data)) capacity 1 0 )
.

Definition solver_entail_wit_2_1 :=
(
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
|--
  “ (1 <= ((@Zlength Z) (groups_data))) ”
  &&  “ (((@Zlength Z) (groups_data)) <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity))) ”
  &&  “ (n = ((@Zlength Z) (groups_data))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (1 <= (buses + 1 )) ”
  &&  “ ((buses + 1 ) <= ((i + 1 ) + 1 )) ”
  &&  “ (0 <= (0 + (Znth i groups_data 0) )) ”
  &&  “ ((0 + (Znth i groups_data 0) ) <= capacity) ”
  &&  “ (GreedyPrefixState ((@sublist Z) (0) ((i + 1 )) (groups_data)) capacity (buses + 1 ) (0 + (Znth i groups_data 0) ) ) ”
  &&  (IntArray.full groups n groups_data )
) \/
(
forall (groups_data: (@list Z)) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  TT && emp 
|--
  “ (GreedyPrefixState ((@sublist Z) (0) ((i + 1 )) (groups_data)) capacity (buses + 1 ) (0 + (Znth i groups_data 0) ) ) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (groups_data: (@list Z)) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (GreedyPrefixState ((@sublist Z) (0) ((i + 1 )) (groups_data)) capacity (buses + 1 ) (0 + (Znth i groups_data 0) ) )
.

Definition solver_entail_wit_2_2 :=
(
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) <= capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
|--
  “ (1 <= ((@Zlength Z) (groups_data))) ”
  &&  “ (((@Zlength Z) (groups_data)) <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity))) ”
  &&  “ (n = ((@Zlength Z) (groups_data))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (1 <= buses) ”
  &&  “ (buses <= ((i + 1 ) + 1 )) ”
  &&  “ (0 <= (used + (Znth i groups_data 0) )) ”
  &&  “ ((used + (Znth i groups_data 0) ) <= capacity) ”
  &&  “ (GreedyPrefixState ((@sublist Z) (0) ((i + 1 )) (groups_data)) capacity buses (used + (Znth i groups_data 0) ) ) ”
  &&  (IntArray.full groups n groups_data )
) \/
(
forall (groups_data: (@list Z)) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) <= capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  TT && emp 
|--
  “ (GreedyPrefixState ((@sublist Z) (0) ((i + 1 )) (groups_data)) capacity buses (used + (Znth i groups_data 0) ) ) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (groups_data: (@list Z)) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) <= capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (GreedyPrefixState ((@sublist Z) (0) ((i + 1 )) (groups_data)) capacity buses (used + (Znth i groups_data 0) ) )
.

Definition solver_return_wit_1 :=
(
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Z) (groups_data)))) (PreH3 : (((@Zlength Z) (groups_data)) <= 100)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH7 : (n = ((@Zlength Z) (groups_data)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= buses)) (PreH11 : (buses <= (i + 1 ))) (PreH12 : (0 <= used)) (PreH13 : (used <= capacity)) (PreH14 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
|--
  “ (Spec capacity groups_data buses ) ”
  &&  (IntArray.full groups n groups_data )
) \/
(
forall (groups_data: (@list Z)) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Z) (groups_data)))) (PreH3 : (((@Zlength Z) (groups_data)) <= 100)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH7 : (n = ((@Zlength Z) (groups_data)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= buses)) (PreH11 : (buses <= (i + 1 ))) (PreH12 : (0 <= used)) (PreH13 : (used <= capacity)) (PreH14 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  TT && emp 
|--
  “ (Spec capacity groups_data buses ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (groups_data: (@list Z)) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Z) (groups_data)))) (PreH3 : (((@Zlength Z) (groups_data)) <= 100)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH7 : (n = ((@Zlength Z) (groups_data)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= buses)) (PreH11 : (buses <= (i + 1 ))) (PreH12 : (0 <= used)) (PreH13 : (used <= capacity)) (PreH14 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (Spec capacity groups_data buses )
.

Definition solver_partial_solve_wit_1 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Z) (groups_data)))) (PreH3 : (((@Zlength Z) (groups_data)) <= 100)) (PreH4 : (1 <= capacity)) (PreH5 : (capacity <= 100)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH7 : (n = ((@Zlength Z) (groups_data)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= buses)) (PreH11 : (buses <= (i + 1 ))) (PreH12 : (0 <= used)) (PreH13 : (used <= capacity)) (PreH14 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
|--
  “ (i < n) ”
  &&  “ (1 <= ((@Zlength Z) (groups_data))) ”
  &&  “ (((@Zlength Z) (groups_data)) <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity))) ”
  &&  “ (n = ((@Zlength Z) (groups_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= buses) ”
  &&  “ (buses <= (i + 1 )) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= capacity) ”
  &&  “ (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used ) ”
  &&  (((groups + (i * sizeof(INT)))) # Int  |-> (Znth i groups_data 0))
  **  (IntArray.missing_i groups i 0 n groups_data )
.

Definition solver_partial_solve_wit_2 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) > capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
|--
  “ ((used + (Znth i groups_data 0) ) > capacity) ”
  &&  “ (i < n) ”
  &&  “ (1 <= ((@Zlength Z) (groups_data))) ”
  &&  “ (((@Zlength Z) (groups_data)) <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity))) ”
  &&  “ (n = ((@Zlength Z) (groups_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= buses) ”
  &&  “ (buses <= (i + 1 )) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= capacity) ”
  &&  “ (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used ) ”
  &&  (((groups + (i * sizeof(INT)))) # Int  |-> (Znth i groups_data 0))
  **  (IntArray.missing_i groups i 0 n groups_data )
.

Definition solver_partial_solve_wit_3 :=
forall (groups_data: (@list Z)) (groups: Z) (n: Z) (capacity: Z) (i: Z) (buses: Z) (used: Z)  (PreH1 : ((used + (Znth i groups_data 0) ) <= capacity)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (groups_data)))) (PreH4 : (((@Zlength Z) (groups_data)) <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity)))) (PreH8 : (n = ((@Zlength Z) (groups_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= buses)) (PreH12 : (buses <= (i + 1 ))) (PreH13 : (0 <= used)) (PreH14 : (used <= capacity)) (PreH15 : (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used )),
  (IntArray.full groups n groups_data )
|--
  “ ((used + (Znth i groups_data 0) ) <= capacity) ”
  &&  “ (i < n) ”
  &&  “ (1 <= ((@Zlength Z) (groups_data))) ”
  &&  “ (((@Zlength Z) (groups_data)) <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (groups_data)))) -> ((1 <= (Znth k groups_data 0)) /\ ((Znth k groups_data 0) <= capacity))) ”
  &&  “ (n = ((@Zlength Z) (groups_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= buses) ”
  &&  “ (buses <= (i + 1 )) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= capacity) ”
  &&  “ (GreedyPrefixState ((@sublist Z) (0) (i) (groups_data)) capacity buses used ) ”
  &&  (((groups + (i * sizeof(INT)))) # Int  |-> (Znth i groups_data 0))
  **  (IntArray.missing_i groups i 0 n groups_data )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.

End VC_Correct.
