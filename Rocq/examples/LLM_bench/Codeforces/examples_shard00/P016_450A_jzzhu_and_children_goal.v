From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P016_450A_jzzhu_and_children_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (wants_data: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as wants), ((_ as n), (_ as m))) =>
  (“ (1 <= ((@Zlength Z) (wants_data))) ”
  &&  “ (((@Zlength Z) (wants_data)) <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth i wants_data 0)) /\ ((Znth i wants_data 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (wants_data))) ”
  &&  (IntArray.full wants n wants_data )))
  (fun '((_ as wants), ((_ as n), (_ as m))) retval =>
  (“ (Spec m wants_data retval ) ”
  &&  (IntArray.full wants n wants_data )))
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
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z)  (PreH1 : (1 <= ((@Zlength Z) (wants_data)))) (PreH2 : (((@Zlength Z) (wants_data)) <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth i wants_data 0)) /\ ((Znth i wants_data 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (wants_data)))),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 1)
  **  ((( &( "wants" ) )) # Ptr  |-> wants)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full wants n wants_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z)  (PreH1 : (1 <= ((@Zlength Z) (wants_data)))) (PreH2 : (((@Zlength Z) (wants_data)) <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth i wants_data 0)) /\ ((Znth i wants_data 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (wants_data)))),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "wants" ) )) # Ptr  |-> wants)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full wants n wants_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z)  (PreH1 : (1 <= ((@Zlength Z) (wants_data)))) (PreH2 : (((@Zlength Z) (wants_data)) <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth i wants_data 0)) /\ ((Znth i wants_data 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (wants_data)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "answer" ) )) # Int  |-> 1)
  **  ((( &( "wants" ) )) # Ptr  |-> wants)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full wants n wants_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Z) (wants_data)))) (PreH3 : (((@Zlength Z) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH7 : (n = ((@Zlength Z) (wants_data)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer )),
  (IntArray.full wants n wants_data )
  **  ((( &( "turns" ) )) # Int  |->_)
  **  ((( &( "wants" ) )) # Ptr  |-> wants)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((((Znth i wants_data 0) + m ) - 1 ) <> (INT_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_5 :=
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Z) (wants_data)))) (PreH3 : (((@Zlength Z) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH7 : (n = ((@Zlength Z) (wants_data)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer )),
  (IntArray.full wants n wants_data )
  **  ((( &( "turns" ) )) # Int  |->_)
  **  ((( &( "wants" ) )) # Ptr  |-> wants)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((Znth i wants_data 0) + m ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i wants_data 0) + m ) - 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Z) (wants_data)))) (PreH3 : (((@Zlength Z) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH7 : (n = ((@Zlength Z) (wants_data)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer )),
  (IntArray.full wants n wants_data )
  **  ((( &( "turns" ) )) # Int  |->_)
  **  ((( &( "wants" ) )) # Ptr  |-> wants)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth i wants_data 0) + m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i wants_data 0) + m )) ”
.

Definition solver_safety_wit_7 :=
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Z) (wants_data)))) (PreH3 : (((@Zlength Z) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH7 : (n = ((@Zlength Z) (wants_data)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer )),
  (IntArray.full wants n wants_data )
  **  ((( &( "turns" ) )) # Int  |->_)
  **  ((( &( "wants" ) )) # Ptr  |-> wants)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) >= best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (wants_data)))) (PreH4 : (((@Zlength Z) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH8 : (n = ((@Zlength Z) (wants_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer )),
  (IntArray.full wants n wants_data )
  **  ((( &( "turns" ) )) # Int  |-> ((((Znth i wants_data 0) + m ) - 1 ) ÷ m ))
  **  ((( &( "wants" ) )) # Ptr  |-> wants)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "best" ) )) # Int  |-> ((((Znth i wants_data 0) + m ) - 1 ) ÷ m ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) >= best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (wants_data)))) (PreH4 : (((@Zlength Z) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH8 : (n = ((@Zlength Z) (wants_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer )),
  (IntArray.full wants n wants_data )
  **  ((( &( "turns" ) )) # Int  |-> ((((Znth i wants_data 0) + m ) - 1 ) ÷ m ))
  **  ((( &( "wants" ) )) # Ptr  |-> wants)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "best" ) )) # Int  |-> ((((Znth i wants_data 0) + m ) - 1 ) ÷ m ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) >= best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (wants_data)))) (PreH4 : (((@Zlength Z) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH8 : (n = ((@Zlength Z) (wants_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer )),
  (IntArray.full wants n wants_data )
  **  ((( &( "wants" ) )) # Ptr  |-> wants)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "best" ) )) # Int  |-> ((((Znth i wants_data 0) + m ) - 1 ) ÷ m ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) >= best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (wants_data)))) (PreH4 : (((@Zlength Z) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH8 : (n = ((@Zlength Z) (wants_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer )),
  (IntArray.full wants n wants_data )
  **  ((( &( "wants" ) )) # Ptr  |-> wants)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "best" ) )) # Int  |-> ((((Znth i wants_data 0) + m ) - 1 ) ÷ m ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) < best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (wants_data)))) (PreH4 : (((@Zlength Z) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH8 : (n = ((@Zlength Z) (wants_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer )),
  (IntArray.full wants n wants_data )
  **  ((( &( "wants" ) )) # Ptr  |-> wants)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) < best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (wants_data)))) (PreH4 : (((@Zlength Z) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH8 : (n = ((@Zlength Z) (wants_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer )),
  (IntArray.full wants n wants_data )
  **  ((( &( "wants" ) )) # Ptr  |-> wants)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z)  (PreH1 : (1 <= ((@Zlength Z) (wants_data)))) (PreH2 : (((@Zlength Z) (wants_data)) <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth i wants_data 0)) /\ ((Znth i wants_data 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (wants_data)))),
  (IntArray.full wants n wants_data )
|--
  “ (1 <= ((@Zlength Z) (wants_data))) ”
  &&  “ (((@Zlength Z) (wants_data)) <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (wants_data))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (LastMaxPrefix m wants_data 0 0 1 ) ”
  &&  (IntArray.full wants n wants_data )
) \/
(
forall (wants_data: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= ((@Zlength Z) (wants_data)))) (PreH2 : (((@Zlength Z) (wants_data)) <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth i wants_data 0)) /\ ((Znth i wants_data 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (wants_data)))),
  TT && emp 
|--
  “ (LastMaxPrefix m wants_data 0 0 1 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (wants_data: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= ((@Zlength Z) (wants_data)))) (PreH2 : (((@Zlength Z) (wants_data)) <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth i wants_data 0)) /\ ((Znth i wants_data 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (wants_data)))),
  (LastMaxPrefix m wants_data 0 0 1 )
.

Definition solver_entail_wit_2_1 :=
(
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) >= best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (wants_data)))) (PreH4 : (((@Zlength Z) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH8 : (n = ((@Zlength Z) (wants_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer )),
  (IntArray.full wants n wants_data )
|--
  “ (1 <= ((@Zlength Z) (wants_data))) ”
  &&  “ (((@Zlength Z) (wants_data)) <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (wants_data))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (LastMaxPrefix m wants_data (i + 1 ) ((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) (i + 1 ) ) ”
  &&  (IntArray.full wants n wants_data )
) \/
(
forall (wants_data: (@list Z)) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) >= best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (wants_data)))) (PreH4 : (((@Zlength Z) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH8 : (n = ((@Zlength Z) (wants_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer )),
  TT && emp 
|--
  “ (LastMaxPrefix m wants_data (i + 1 ) ((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (wants_data: (@list Z)) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) >= best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (wants_data)))) (PreH4 : (((@Zlength Z) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH8 : (n = ((@Zlength Z) (wants_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer )),
  (LastMaxPrefix m wants_data (i + 1 ) ((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) (i + 1 ) )
.

Definition solver_entail_wit_2_2 :=
(
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) < best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (wants_data)))) (PreH4 : (((@Zlength Z) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH8 : (n = ((@Zlength Z) (wants_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer )),
  (IntArray.full wants n wants_data )
|--
  “ (1 <= ((@Zlength Z) (wants_data))) ”
  &&  “ (((@Zlength Z) (wants_data)) <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (wants_data))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (LastMaxPrefix m wants_data (i + 1 ) best answer ) ”
  &&  (IntArray.full wants n wants_data )
) \/
(
forall (wants_data: (@list Z)) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) < best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (wants_data)))) (PreH4 : (((@Zlength Z) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH8 : (n = ((@Zlength Z) (wants_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer )),
  TT && emp 
|--
  “ (LastMaxPrefix m wants_data (i + 1 ) best answer ) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (wants_data: (@list Z)) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (((((Znth i wants_data 0) + m ) - 1 ) ÷ m ) < best)) (PreH2 : (i < n)) (PreH3 : (1 <= ((@Zlength Z) (wants_data)))) (PreH4 : (((@Zlength Z) (wants_data)) <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH8 : (n = ((@Zlength Z) (wants_data)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (LastMaxPrefix m wants_data i best answer )),
  (LastMaxPrefix m wants_data (i + 1 ) best answer )
.

Definition solver_return_wit_1 :=
(
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Z) (wants_data)))) (PreH3 : (((@Zlength Z) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH7 : (n = ((@Zlength Z) (wants_data)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer )),
  (IntArray.full wants n wants_data )
|--
  “ (Spec m wants_data answer ) ”
  &&  (IntArray.full wants n wants_data )
) \/
(
forall (wants_data: (@list Z)) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Z) (wants_data)))) (PreH3 : (((@Zlength Z) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH7 : (n = ((@Zlength Z) (wants_data)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer )),
  TT && emp 
|--
  “ (Spec m wants_data answer ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (wants_data: (@list Z)) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Z) (wants_data)))) (PreH3 : (((@Zlength Z) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH7 : (n = ((@Zlength Z) (wants_data)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer )),
  (Spec m wants_data answer )
.

Definition solver_partial_solve_wit_1 :=
forall (wants_data: (@list Z)) (wants: Z) (n: Z) (m: Z) (i: Z) (answer: Z) (best: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= ((@Zlength Z) (wants_data)))) (PreH3 : (((@Zlength Z) (wants_data)) <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100)))) (PreH7 : (n = ((@Zlength Z) (wants_data)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (LastMaxPrefix m wants_data i best answer )),
  (IntArray.full wants n wants_data )
|--
  “ (i < n) ”
  &&  “ (1 <= ((@Zlength Z) (wants_data))) ”
  &&  “ (((@Zlength Z) (wants_data)) <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (wants_data)))) -> ((1 <= (Znth j wants_data 0)) /\ ((Znth j wants_data 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (wants_data))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (LastMaxPrefix m wants_data i best answer ) ”
  &&  (((wants + (i * sizeof(INT)))) # Int  |-> (Znth i wants_data 0))
  **  (IntArray.missing_i wants i 0 n wants_data )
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

End VC_Correct.
