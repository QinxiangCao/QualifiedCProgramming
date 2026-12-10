From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8; i32], i32)%ctype :=
  fun F =>
ALL (text: (@list Z)),
HoareFun ([ * i8; i32], i32)%ctype
  (fun '((_ as s), (_ as n)) =>
  (“ (3 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as s), (_ as n)) retval =>
  (“ (Spec text retval ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )))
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
forall (text: (@list Z)) (s: Z) (n: Z)  (PreH1 : (3 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_2 :=
forall (text: (@list Z)) (s: Z) (n: Z)  (PreH1 : (3 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (text: (@list Z)) (s: Z) (n: Z)  (PreH1 : (3 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : (3 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (0 <= i)) (PreH6 : ((i + 2 ) <= n)) (PreH7 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH8 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH9 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH10 : (1 <= answer)) (PreH11 : (answer <= (n - 1 ))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((i + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition solver_safety_wit_5 :=
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : (3 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (0 <= i)) (PreH6 : ((i + 2 ) <= n)) (PreH7 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH8 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH9 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH10 : (1 <= answer)) (PreH11 : (answer <= (n - 1 ))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_6 :=
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((i + 2 ) < n)) (PreH2 : (3 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : (0 <= i)) (PreH7 : ((i + 2 ) <= n)) (PreH8 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH9 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH10 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH11 : (1 <= answer)) (PreH12 : (answer <= (n - 1 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((i + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition solver_safety_wit_7 :=
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((i + 2 ) < n)) (PreH2 : (3 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : (0 <= i)) (PreH7 : ((i + 2 ) <= n)) (PreH8 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH9 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH10 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH11 : (1 <= answer)) (PreH12 : (answer <= (n - 1 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_8 :=
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((answer - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer - 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> (answer - 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> (answer - 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (text: (@list Z)) (s: Z) (n: Z)  (PreH1 : (3 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (3 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= 0) ”
  &&  “ ((0 + 2 ) <= n) ”
  &&  “ (0 <= (EqualGapTwoCount (text) (0))) ”
  &&  “ ((EqualGapTwoCount (text) (0)) <= 0) ”
  &&  “ ((n - 1 ) = ((n - 1 ) - (EqualGapTwoCount (text) (0)) )) ”
  &&  “ (1 <= (n - 1 )) ”
  &&  “ ((n - 1 ) <= (n - 1 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (text: (@list Z)) (n: Z)  (PreH1 : (3 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  TT && emp 
|--
  “ ((n - 1 ) = ((n - 1 ) - (EqualGapTwoCount (text) (0)) )) ”
  &&  “ ((EqualGapTwoCount (text) (0)) <= 0) ”
  &&  “ (0 <= (EqualGapTwoCount (text) (0))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (text: (@list Z)) (n: Z)  (PreH1 : (3 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  ((n - 1 ) = ((n - 1 ) - (EqualGapTwoCount (text) (0)) ))
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (text: (@list Z)) (n: Z)  (PreH1 : (3 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  ((EqualGapTwoCount (text) (0)) <= 0)
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (text: (@list Z)) (n: Z)  (PreH1 : (3 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  (0 <= (EqualGapTwoCount (text) (0)))
.

Definition solver_entail_wit_2_1 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (3 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ (((i + 1 ) + 2 ) <= n) ”
  &&  “ (0 <= (EqualGapTwoCount (text) ((i + 1 )))) ”
  &&  “ ((EqualGapTwoCount (text) ((i + 1 ))) <= (i + 1 )) ”
  &&  “ ((answer - 1 ) = ((n - 1 ) - (EqualGapTwoCount (text) ((i + 1 ))) )) ”
  &&  “ (1 <= (answer - 1 )) ”
  &&  “ ((answer - 1 ) <= (n - 1 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (text: (@list Z)) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  TT && emp 
|--
  “ (1 <= (answer - 1 )) ”
  &&  “ ((answer - 1 ) = ((n - 1 ) - (EqualGapTwoCount (text) ((i + 1 ))) )) ”
  &&  “ ((EqualGapTwoCount (text) ((i + 1 ))) <= (i + 1 )) ”
  &&  “ (0 <= (EqualGapTwoCount (text) ((i + 1 )))) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (text: (@list Z)) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  (1 <= (answer - 1 ))
.

Definition solver_entail_wit_2_1_split_goal_2 :=
forall (text: (@list Z)) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  ((answer - 1 ) = ((n - 1 ) - (EqualGapTwoCount (text) ((i + 1 ))) ))
.

Definition solver_entail_wit_2_1_split_goal_3 :=
forall (text: (@list Z)) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  ((EqualGapTwoCount (text) ((i + 1 ))) <= (i + 1 ))
.

Definition solver_entail_wit_2_1_split_goal_4 :=
forall (text: (@list Z)) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  (0 <= (EqualGapTwoCount (text) ((i + 1 ))))
.

Definition solver_entail_wit_2_2 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (3 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ (((i + 1 ) + 2 ) <= n) ”
  &&  “ (0 <= (EqualGapTwoCount (text) ((i + 1 )))) ”
  &&  “ ((EqualGapTwoCount (text) ((i + 1 ))) <= (i + 1 )) ”
  &&  “ (answer = ((n - 1 ) - (EqualGapTwoCount (text) ((i + 1 ))) )) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer <= (n - 1 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (text: (@list Z)) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  TT && emp 
|--
  “ (answer = ((n - 1 ) - (EqualGapTwoCount (text) ((i + 1 ))) )) ”
  &&  “ ((EqualGapTwoCount (text) ((i + 1 ))) <= (i + 1 )) ”
  &&  “ (0 <= (EqualGapTwoCount (text) ((i + 1 )))) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (text: (@list Z)) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  (answer = ((n - 1 ) - (EqualGapTwoCount (text) ((i + 1 ))) ))
.

Definition solver_entail_wit_2_2_split_goal_2 :=
forall (text: (@list Z)) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  ((EqualGapTwoCount (text) ((i + 1 ))) <= (i + 1 ))
.

Definition solver_entail_wit_2_2_split_goal_3 :=
forall (text: (@list Z)) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : ((i + 2 ) < n)) (PreH3 : (3 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH6 : (n = ((@Zlength Z) (text)))) (PreH7 : (0 <= i)) (PreH8 : ((i + 2 ) <= n)) (PreH9 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1 ))),
  (0 <= (EqualGapTwoCount (text) ((i + 1 ))))
.

Definition solver_return_wit_1 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((i + 2 ) >= n)) (PreH2 : (3 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : (0 <= i)) (PreH7 : ((i + 2 ) <= n)) (PreH8 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH9 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH10 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH11 : (1 <= answer)) (PreH12 : (answer <= (n - 1 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (Spec text answer ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (text: (@list Z)) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((i + 2 ) >= n)) (PreH2 : (3 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : (0 <= i)) (PreH7 : ((i + 2 ) <= n)) (PreH8 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH9 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH10 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH11 : (1 <= answer)) (PreH12 : (answer <= (n - 1 ))),
  TT && emp 
|--
  “ (Spec text answer ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (text: (@list Z)) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((i + 2 ) >= n)) (PreH2 : (3 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : (0 <= i)) (PreH7 : ((i + 2 ) <= n)) (PreH8 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH9 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH10 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH11 : (1 <= answer)) (PreH12 : (answer <= (n - 1 ))),
  (Spec text answer )
.

Definition solver_partial_solve_wit_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((i + 2 ) < n)) (PreH2 : (3 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : (0 <= i)) (PreH7 : ((i + 2 ) <= n)) (PreH8 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH9 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH10 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH11 : (1 <= answer)) (PreH12 : (answer <= (n - 1 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((i + 2 ) < n) ”
  &&  “ (3 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 2 ) <= n) ”
  &&  “ (0 <= (EqualGapTwoCount (text) (i))) ”
  &&  “ ((EqualGapTwoCount (text) (i)) <= i) ”
  &&  “ (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) )) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer <= (n - 1 )) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (i: Z) (answer: Z)  (PreH1 : ((i + 2 ) < n)) (PreH2 : (3 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122)))) (PreH5 : (n = ((@Zlength Z) (text)))) (PreH6 : (0 <= i)) (PreH7 : ((i + 2 ) <= n)) (PreH8 : (0 <= (EqualGapTwoCount (text) (i)))) (PreH9 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH10 : (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) ))) (PreH11 : (1 <= answer)) (PreH12 : (answer <= (n - 1 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((i + 2 ) < n) ”
  &&  “ (3 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (text)))) -> ((97 <= (Znth k text 0)) /\ ((Znth k text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 2 ) <= n) ”
  &&  “ (0 <= (EqualGapTwoCount (text) (i))) ”
  &&  “ ((EqualGapTwoCount (text) (i)) <= i) ”
  &&  “ (answer = ((n - 1 ) - (EqualGapTwoCount (text) (i)) )) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer <= (n - 1 )) ”
  &&  (((s + ((i + 2 ) * sizeof(CHAR)))) # Char  |-> (Znth (i + 2 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s (i + 2 ) 0 (n + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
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

End VC_Correct.
