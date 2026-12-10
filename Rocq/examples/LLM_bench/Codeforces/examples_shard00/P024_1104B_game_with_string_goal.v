From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P024_1104B_game_with_string_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8], i32)%ctype :=
  fun F =>
ALL (text: (@list Z)),
HoareFun ([ * i8], i32)%ctype
  (fun s =>
  (“ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full ( &( "stack" ) ) 100005 )))
  (fun s retval =>
  (“ (Spec text retval ) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full ( &( "stack" ) ) 100005 )))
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
forall (text: (@list Z)) (s: Z)  (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))),
  ((( &( "moves" ) )) # Int  |->_)
  **  ((( &( "top" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full ( &( "stack" ) ) 100005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (text: (@list Z)) (s: Z)  (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))),
  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full ( &( "stack" ) ) 100005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (text: (@list Z)) (s: Z)  (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "moves" ) )) # Int  |-> 0)
  **  ((( &( "top" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full ( &( "stack" ) ) 100005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top <> 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ ((top - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top <> 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) = (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ ((top - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) = (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) = (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> (top - 1 ))
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ ((moves + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (moves + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) = (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> (top - 1 ))
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top = 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full ( &( "stack" ) ) (top + 1 ) ((@app Z) (reduced) (((@cons Z) ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stack" ) ) (top + 1 ) 100005 )
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "moves" ) )) # Int  |-> moves)
|--
  “ ((top + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top = 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full ( &( "stack" ) ) (top + 1 ) ((@app Z) (reduced) (((@cons Z) ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stack" ) ) (top + 1 ) 100005 )
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "moves" ) )) # Int  |-> moves)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) <> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full ( &( "stack" ) ) (top + 1 ) ((@app Z) (reduced) (((@cons Z) ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stack" ) ) (top + 1 ) 100005 )
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "moves" ) )) # Int  |-> moves)
|--
  “ ((top + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) <> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full ( &( "stack" ) ) (top + 1 ) ((@app Z) (reduced) (((@cons Z) ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stack" ) ) (top + 1 ) 100005 )
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "moves" ) )) # Int  |-> moves)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) = (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> (top - 1 ))
  **  ((( &( "moves" ) )) # Int  |-> (moves + 1 ))
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) = (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> (top - 1 ))
  **  ((( &( "moves" ) )) # Int  |-> (moves + 1 ))
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top = 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full ( &( "stack" ) ) (top + 1 ) ((@app Z) (reduced) (((@cons Z) ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stack" ) ) (top + 1 ) 100005 )
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> (top + 1 ))
  **  ((( &( "moves" ) )) # Int  |-> moves)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top = 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full ( &( "stack" ) ) (top + 1 ) ((@app Z) (reduced) (((@cons Z) ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stack" ) ) (top + 1 ) 100005 )
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> (top + 1 ))
  **  ((( &( "moves" ) )) # Int  |-> moves)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) <> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full ( &( "stack" ) ) (top + 1 ) ((@app Z) (reduced) (((@cons Z) ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stack" ) ) (top + 1 ) 100005 )
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> (top + 1 ))
  **  ((( &( "moves" ) )) # Int  |-> moves)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) <> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full ( &( "stack" ) ) (top + 1 ) ((@app Z) (reduced) (((@cons Z) ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stack" ) ) (top + 1 ) 100005 )
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> (top + 1 ))
  **  ((( &( "moves" ) )) # Int  |-> moves)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 100000)) (PreH3 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH4 : (0 <= i)) (PreH5 : (i <= ((@Zlength Z) (text)))) (PreH6 : (0 <= top)) (PreH7 : (top <= i)) (PreH8 : (top = ((@Zlength Z) (reduced)))) (PreH9 : (0 <= moves)) (PreH10 : (moves <= i)) (PreH11 : (i = (top + (2 * moves ) ))) (PreH12 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH13 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (text: (@list Z)) (s: Z)  (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full ( &( "stack" ) ) 100005 )
|--
  EX (reduced: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (text))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = ((@Zlength Z) (reduced))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = (0 + (2 * 0 ) )) ”
  &&  “ (PrefixGameState ((@sublist Z) (0) (0) (text)) reduced 0 ) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) 0 reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) 0 100005 )
) \/
(
forall (text: (@list Z))  (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))),
  TT && emp 
|--
  “ (PrefixGameState ((@sublist Z) (0) (0) (text)) (@nil Z) 0 ) ”
  &&  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (text: (@list Z))  (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))),
  (PrefixGameState ((@sublist Z) (0) (0) (text)) (@nil Z) 0 )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (text: (@list Z))  (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))),
  (0 = ((@Zlength Z) ((@nil Z))))
.

Definition solver_entail_wit_2_1 :=
(
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) = (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  EX (reduced_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (text))) ”
  &&  “ (0 <= (top - 1 )) ”
  &&  “ ((top - 1 ) <= (i + 1 )) ”
  &&  “ ((top - 1 ) = ((@Zlength Z) (reduced_2))) ”
  &&  “ (0 <= (moves + 1 )) ”
  &&  “ ((moves + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) = ((top - 1 ) + (2 * (moves + 1 ) ) )) ”
  &&  “ (PrefixGameState ((@sublist Z) (0) ((i + 1 )) (text)) reduced_2 (moves + 1 ) ) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) (top - 1 ) reduced_2 )
  **  (CharArray.undef_seg ( &( "stack" ) ) (top - 1 ) 100005 )
) \/
(
forall (text: (@list Z)) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) = (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  EX (reduced_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (text))) ”
  &&  “ (0 <= (top - 1 )) ”
  &&  “ ((top - 1 ) <= (i + 1 )) ”
  &&  “ ((top - 1 ) = ((@Zlength Z) (reduced_2))) ”
  &&  “ (0 <= (moves + 1 )) ”
  &&  “ ((moves + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) = ((top - 1 ) + (2 * (moves + 1 ) ) )) ”
  &&  “ (PrefixGameState ((@sublist Z) (0) ((i + 1 )) (text)) reduced_2 (moves + 1 ) ) ”
  &&  (CharArray.full ( &( "stack" ) ) (top - 1 ) reduced_2 )
  **  (CharArray.undef_seg ( &( "stack" ) ) (top - 1 ) 100005 )
).

Definition solver_entail_wit_2_2 :=
(
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top = 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full ( &( "stack" ) ) (top + 1 ) ((@app Z) (reduced) (((@cons Z) ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stack" ) ) (top + 1 ) 100005 )
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (reduced_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (text))) ”
  &&  “ (0 <= (top + 1 )) ”
  &&  “ ((top + 1 ) <= (i + 1 )) ”
  &&  “ ((top + 1 ) = ((@Zlength Z) (reduced_2))) ”
  &&  “ (0 <= moves) ”
  &&  “ (moves <= (i + 1 )) ”
  &&  “ ((i + 1 ) = ((top + 1 ) + (2 * moves ) )) ”
  &&  “ (PrefixGameState ((@sublist Z) (0) ((i + 1 )) (text)) reduced_2 moves ) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) (top + 1 ) reduced_2 )
  **  (CharArray.undef_seg ( &( "stack" ) ) (top + 1 ) 100005 )
) \/
(
forall (text: (@list Z)) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top = 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  TT && emp 
|--
  “ (PrefixGameState ((@sublist Z) (0) (((top + (2 * moves ) ) + 1 )) (text)) ((@app Z) (reduced) (((@cons Z) ((Znth (top + (2 * moves ) ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) moves ) ”
  &&  “ ((0 + 1 ) = ((@Zlength Z) (((@app Z) (reduced) (((@cons Z) ((Znth (top + (2 * moves ) ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z)))))))) ”
  &&  “ (((top + (2 * moves ) ) + 1 ) <= ((@Zlength Z) (text))) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (text: (@list Z)) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top = 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (PrefixGameState ((@sublist Z) (0) (((top + (2 * moves ) ) + 1 )) (text)) ((@app Z) (reduced) (((@cons Z) ((Znth (top + (2 * moves ) ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) moves )
.

Definition solver_entail_wit_2_2_split_goal_2 :=
forall (text: (@list Z)) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top = 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  ((0 + 1 ) = ((@Zlength Z) (((@app Z) (reduced) (((@cons Z) ((Znth (top + (2 * moves ) ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))))))
.

Definition solver_entail_wit_2_2_split_goal_3 :=
forall (text: (@list Z)) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top = 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (((top + (2 * moves ) ) + 1 ) <= ((@Zlength Z) (text)))
.

Definition solver_entail_wit_2_3 :=
(
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) <> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full ( &( "stack" ) ) (top + 1 ) ((@app Z) (reduced) (((@cons Z) ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stack" ) ) (top + 1 ) 100005 )
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (reduced_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (text))) ”
  &&  “ (0 <= (top + 1 )) ”
  &&  “ ((top + 1 ) <= (i + 1 )) ”
  &&  “ ((top + 1 ) = ((@Zlength Z) (reduced_2))) ”
  &&  “ (0 <= moves) ”
  &&  “ (moves <= (i + 1 )) ”
  &&  “ ((i + 1 ) = ((top + 1 ) + (2 * moves ) )) ”
  &&  “ (PrefixGameState ((@sublist Z) (0) ((i + 1 )) (text)) reduced_2 moves ) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) (top + 1 ) reduced_2 )
  **  (CharArray.undef_seg ( &( "stack" ) ) (top + 1 ) 100005 )
) \/
(
forall (text: (@list Z)) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) <> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  TT && emp 
|--
  “ (PrefixGameState ((@sublist Z) (0) (((top + (2 * moves ) ) + 1 )) (text)) ((@app Z) (reduced) (((@cons Z) ((Znth (top + (2 * moves ) ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) moves ) ”
  &&  “ ((top + 1 ) = ((@Zlength Z) (((@app Z) (reduced) (((@cons Z) ((Znth (top + (2 * moves ) ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z)))))))) ”
  &&  “ (((top + (2 * moves ) ) + 1 ) <= ((@Zlength Z) (text))) ”
  &&  emp
).

Definition solver_entail_wit_2_3_split_goal_1 :=
forall (text: (@list Z)) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) <> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (PrefixGameState ((@sublist Z) (0) (((top + (2 * moves ) ) + 1 )) (text)) ((@app Z) (reduced) (((@cons Z) ((Znth (top + (2 * moves ) ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) moves )
.

Definition solver_entail_wit_2_3_split_goal_2 :=
forall (text: (@list Z)) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) <> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  ((top + 1 ) = ((@Zlength Z) (((@app Z) (reduced) (((@cons Z) ((Znth (top + (2 * moves ) ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))))))
.

Definition solver_entail_wit_2_3_split_goal_3 :=
forall (text: (@list Z)) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) <> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (((top + (2 * moves ) ) + 1 ) <= ((@Zlength Z) (text)))
.

Definition solver_return_wit_1 :=
(
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 100000)) (PreH3 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH4 : (0 <= i)) (PreH5 : (i <= ((@Zlength Z) (text)))) (PreH6 : (0 <= top)) (PreH7 : (top <= i)) (PreH8 : (top = ((@Zlength Z) (reduced)))) (PreH9 : (0 <= moves)) (PreH10 : (moves <= i)) (PreH11 : (i = (top + (2 * moves ) ))) (PreH12 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH13 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ (Spec text (Z.land moves 1) ) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full ( &( "stack" ) ) 100005 )
) \/
(
forall (text: (@list Z)) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 100000)) (PreH3 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH4 : (0 <= i)) (PreH5 : (i <= ((@Zlength Z) (text)))) (PreH6 : (0 <= top)) (PreH7 : (top <= i)) (PreH8 : (top = ((@Zlength Z) (reduced)))) (PreH9 : (0 <= moves)) (PreH10 : (moves <= i)) (PreH11 : (i = (top + (2 * moves ) ))) (PreH12 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH13 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ (Spec text (Z.land moves 1) ) ”
  &&  (CharArray.undef_full ( &( "stack" ) ) 100005 )
).

Definition solver_return_wit_1_split_goal_1 :=
forall (text: (@list Z)) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 100000)) (PreH3 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH4 : (0 <= i)) (PreH5 : (i <= ((@Zlength Z) (text)))) (PreH6 : (0 <= top)) (PreH7 : (top <= i)) (PreH8 : (top = ((@Zlength Z) (reduced)))) (PreH9 : (0 <= moves)) (PreH10 : (moves <= i)) (PreH11 : (i = (top + (2 * moves ) ))) (PreH12 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH13 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ (Spec text (Z.land moves 1) ) ”
.

Definition solver_return_wit_1_split_goal_spatial :=
forall (text: (@list Z)) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 100000)) (PreH3 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH4 : (0 <= i)) (PreH5 : (i <= ((@Zlength Z) (text)))) (PreH6 : (0 <= top)) (PreH7 : (top <= i)) (PreH8 : (top = ((@Zlength Z) (reduced)))) (PreH9 : (0 <= moves)) (PreH10 : (moves <= i)) (PreH11 : (i = (top + (2 * moves ) ))) (PreH12 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH13 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  (CharArray.undef_full ( &( "stack" ) ) 100005 )
.

Definition solver_partial_solve_wit_1 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 100000)) (PreH3 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH4 : (0 <= i)) (PreH5 : (i <= ((@Zlength Z) (text)))) (PreH6 : (0 <= top)) (PreH7 : (top <= i)) (PreH8 : (top = ((@Zlength Z) (reduced)))) (PreH9 : (0 <= moves)) (PreH10 : (moves <= i)) (PreH11 : (i = (top + (2 * moves ) ))) (PreH12 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (text))) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= i) ”
  &&  “ (top = ((@Zlength Z) (reduced))) ”
  &&  “ (0 <= moves) ”
  &&  “ (moves <= i) ”
  &&  “ (i = (top + (2 * moves ) )) ”
  &&  “ (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
.

Definition solver_partial_solve_wit_2 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top <> 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ (top <> 0) ”
  &&  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (text))) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= i) ”
  &&  “ (top = ((@Zlength Z) (reduced))) ”
  &&  “ (0 <= moves) ”
  &&  “ (moves <= i) ”
  &&  “ (i = (top + (2 * moves ) )) ”
  &&  “ (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves ) ”
  &&  “ ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((( &( "stack" ) ) + ((top - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (top - 1 ) reduced 0))
  **  (CharArray.missing_i ( &( "stack" ) ) (top - 1 ) 0 top reduced )
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
.

Definition solver_partial_solve_wit_3 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top <> 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ (top <> 0) ”
  &&  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (text))) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= i) ”
  &&  “ (top = ((@Zlength Z) (reduced))) ”
  &&  “ (0 <= moves) ”
  &&  “ (moves <= i) ”
  &&  “ (i = (top + (2 * moves ) )) ”
  &&  “ (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves ) ”
  &&  “ ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
.

Definition solver_partial_solve_wit_4 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top = 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ (top = 0) ”
  &&  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (text))) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= i) ”
  &&  “ (top = ((@Zlength Z) (reduced))) ”
  &&  “ (0 <= moves) ”
  &&  “ (moves <= i) ”
  &&  “ (i = (top + (2 * moves ) )) ”
  &&  “ (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves ) ”
  &&  “ ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
.

Definition solver_partial_solve_wit_5 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : (top = 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (text)))) (PreH7 : (0 <= top)) (PreH8 : (top <= i)) (PreH9 : (top = ((@Zlength Z) (reduced)))) (PreH10 : (0 <= moves)) (PreH11 : (moves <= i)) (PreH12 : (i = (top + (2 * moves ) ))) (PreH13 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH14 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ (top = 0) ”
  &&  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (text))) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= i) ”
  &&  “ (top = ((@Zlength Z) (reduced))) ”
  &&  “ (0 <= moves) ”
  &&  “ (moves <= i) ”
  &&  “ (i = (top + (2 * moves ) )) ”
  &&  “ (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves ) ”
  &&  “ ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((( &( "stack" ) ) + (top * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg ( &( "stack" ) ) (top + 1 ) 100005 )
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
.

Definition solver_partial_solve_wit_6 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) <> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ ((Znth (top - 1 ) reduced 0) <> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ”
  &&  “ (top <> 0) ”
  &&  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (text))) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= i) ”
  &&  “ (top = ((@Zlength Z) (reduced))) ”
  &&  “ (0 <= moves) ”
  &&  “ (moves <= i) ”
  &&  “ (i = (top + (2 * moves ) )) ”
  &&  “ (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves ) ”
  &&  “ ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
.

Definition solver_partial_solve_wit_7 :=
forall (text: (@list Z)) (s: Z) (reduced: (@list Z)) (i: Z) (top: Z) (moves: Z)  (PreH1 : ((Znth (top - 1 ) reduced 0) <> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (top <> 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (text)))) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (reduced)))) (PreH11 : (0 <= moves)) (PreH12 : (moves <= i)) (PreH13 : (i = (top + (2 * moves ) ))) (PreH14 : (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves )) (PreH15 : ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
  **  (CharArray.undef_seg ( &( "stack" ) ) top 100005 )
|--
  “ ((Znth (top - 1 ) reduced 0) <> (Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0)) ”
  &&  “ (top <> 0) ”
  &&  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (text))) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= i) ”
  &&  “ (top = ((@Zlength Z) (reduced))) ”
  &&  “ (0 <= moves) ”
  &&  “ (moves <= i) ”
  &&  “ (i = (top + (2 * moves ) )) ”
  &&  “ (PrefixGameState ((@sublist Z) (0) (i) (text)) reduced moves ) ”
  &&  “ ((Znth i ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((( &( "stack" ) ) + (top * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg ( &( "stack" ) ) (top + 1 ) 100005 )
  **  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stack" ) ) top reduced )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.

End VC_Correct.
