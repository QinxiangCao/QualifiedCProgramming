From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i64;  * i64; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (trees: (@list (Z * Z))),
ALL (positions: (@list Z)),
ALL (heights: (@list Z)),
HoareFun ([ * i64;  * i64; i32], i32)%ctype
  (fun '((_ as x), ((_ as h), (_ as n))) =>
  (“ (1 <= ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (((@Zlength (Z * Z)) (trees)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (trees)))) -> (((1 <= ((@fst Z Z) ((Znth i trees inhabitant)))) /\ (((@fst Z Z) ((Znth i trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth i trees inhabitant)))) /\ (((@snd Z Z) ((Znth i trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@fst Z Z) ((Znth i trees inhabitant))) = (Znth i positions 0)) /\ (((@snd Z Z) ((Znth i trees inhabitant))) = (Znth i heights 0)))) ”
  &&  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )))
  (fun '((_ as x), ((_ as h), (_ as n))) retval =>
  (“ (Spec trees retval ) ”
  &&  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )))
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
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z)  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@Zlength (Z * Z)) (trees)))) (PreH2 : (((@Zlength (Z * Z)) (trees)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (trees)))) -> (((1 <= ((@fst Z Z) ((Znth i trees inhabitant)))) /\ (((@fst Z Z) ((Znth i trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth i trees inhabitant)))) /\ (((@snd Z Z) ((Znth i trees inhabitant))) <= 1000000000))))) (PreH4 : (Pre trees )) (PreH5 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@fst Z Z) ((Znth i trees inhabitant))) = (Znth i positions 0)) /\ (((@snd Z Z) ((Znth i trees inhabitant))) = (Znth i heights 0))))),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_2 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z)  `(Inhabited (Z * Z)) (PreH1 : (n > 2)) (PreH2 : (1 <= ((@Zlength (Z * Z)) (trees)))) (PreH3 : (((@Zlength (Z * Z)) (trees)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (trees)))) -> (((1 <= ((@fst Z Z) ((Znth i trees inhabitant)))) /\ (((@fst Z Z) ((Znth i trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth i trees inhabitant)))) /\ (((@snd Z Z) ((Znth i trees inhabitant))) <= 1000000000))))) (PreH5 : (Pre trees )) (PreH6 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@fst Z Z) ((Znth i trees inhabitant))) = (Znth i positions 0)) /\ (((@snd Z Z) ((Znth i trees inhabitant))) = (Znth i heights 0))))),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_3 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z)  `(Inhabited (Z * Z)) (PreH1 : (n > 2)) (PreH2 : (1 <= ((@Zlength (Z * Z)) (trees)))) (PreH3 : (((@Zlength (Z * Z)) (trees)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (trees)))) -> (((1 <= ((@fst Z Z) ((Znth i trees inhabitant)))) /\ (((@fst Z Z) ((Znth i trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth i trees inhabitant)))) /\ (((@snd Z Z) ((Znth i trees inhabitant))) <= 1000000000))))) (PreH5 : (Pre trees )) (PreH6 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@fst Z Z) ((Znth i trees inhabitant))) = (Znth i positions 0)) /\ (((@snd Z Z) ((Znth i trees inhabitant))) = (Znth i heights 0))))),
  ((( &( "occupied" ) )) # Int64  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 2)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z)  `(Inhabited (Z * Z)) (PreH1 : (n > 2)) (PreH2 : (1 <= ((@Zlength (Z * Z)) (trees)))) (PreH3 : (((@Zlength (Z * Z)) (trees)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (trees)))) -> (((1 <= ((@fst Z Z) ((Znth i trees inhabitant)))) /\ (((@fst Z Z) ((Znth i trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth i trees inhabitant)))) /\ (((@snd Z Z) ((Znth i trees inhabitant))) <= 1000000000))))) (PreH5 : (Pre trees )) (PreH6 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@fst Z Z) ((Znth i trees inhabitant))) = (Znth i positions 0)) /\ (((@snd Z Z) ((Znth i trees inhabitant))) = (Znth i heights 0))))),
  ((( &( "i" ) )) # Int  |->_)
  **  (Int64Array.full x n positions )
  **  ((( &( "occupied" ) )) # Int64  |-> (Znth 0 positions 0))
  **  ((( &( "answer" ) )) # Int  |-> 2)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full h n heights )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (positions)) = n)) (PreH5 : (((@Zlength Z) (heights)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH7 : (Pre trees )) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH9 : (1 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (2 <= answer)) (PreH12 : (answer <= (i + 1 ))) (PreH13 : (PrefixFellingState trees i occupied answer )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
  **  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (positions)) = n)) (PreH5 : (((@Zlength Z) (heights)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH7 : (Pre trees )) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH9 : (1 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (2 <= answer)) (PreH12 : (answer <= (i + 1 ))) (PreH13 : (PrefixFellingState trees i occupied answer )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
  **  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (positions)) = n)) (PreH6 : (((@Zlength Z) (heights)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH8 : (Pre trees )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1 ))) (PreH14 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ (((Znth i positions 0) - (Znth i heights 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i positions 0) - (Znth i heights 0) )) ”
) \/
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (positions)) = n)) (PreH6 : (((@Zlength Z) (heights)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH8 : (Pre trees )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1 ))) (PreH14 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ (((Znth i positions 0) - (Znth i heights 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i positions 0) - (Znth i heights 0) )) ”
).

Definition solver_safety_wit_7_split_goal_1 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (positions)) = n)) (PreH6 : (((@Zlength Z) (heights)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH8 : (Pre trees )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1 ))) (PreH14 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ (((Znth i positions 0) - (Znth i heights 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_7_split_goal_2 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (positions)) = n)) (PreH6 : (((@Zlength Z) (heights)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH8 : (Pre trees )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1 ))) (PreH14 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ ((INT64_MIN) <= ((Znth i positions 0) - (Znth i heights 0) )) ”
.

Definition solver_safety_wit_8 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) > occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ ((answer + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) > occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_11 :=
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ (((Znth i positions 0) + (Znth i heights 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i positions 0) + (Znth i heights 0) )) ”
) \/
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ (((Znth i positions 0) + (Znth i heights 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i positions 0) + (Znth i heights 0) )) ”
).

Definition solver_safety_wit_11_split_goal_1 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ (((Znth i positions 0) + (Znth i heights 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_11_split_goal_2 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ ((INT64_MIN) <= ((Znth i positions 0) + (Znth i heights 0) )) ”
.

Definition solver_safety_wit_12 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ ((answer + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ (((Znth i positions 0) + (Znth i heights 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i positions 0) + (Znth i heights 0) )) ”
) \/
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ (((Znth i positions 0) + (Znth i heights 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i positions 0) + (Znth i heights 0) )) ”
).

Definition solver_safety_wit_15_split_goal_1 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ (((Znth i positions 0) + (Znth i heights 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_15_split_goal_2 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  ((( &( "occupied" ) )) # Int64  |-> occupied)
|--
  “ ((INT64_MIN) <= ((Znth i positions 0) + (Znth i heights 0) )) ”
.

Definition solver_safety_wit_16 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) > occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  ((( &( "occupied" ) )) # Int64  |-> (Znth i positions 0))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) > occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  ((( &( "occupied" ) )) # Int64  |-> (Znth i positions 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  ((( &( "occupied" ) )) # Int64  |-> ((Znth i positions 0) + (Znth i heights 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
  **  ((( &( "occupied" ) )) # Int64  |-> ((Znth i positions 0) + (Znth i heights 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) >= (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> (Znth i positions 0))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) >= (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "h" ) )) # Ptr  |-> h)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "occupied" ) )) # Int64  |-> (Znth i positions 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z)  `(Inhabited (Z * Z)) (PreH1 : (n > 2)) (PreH2 : (1 <= ((@Zlength (Z * Z)) (trees)))) (PreH3 : (((@Zlength (Z * Z)) (trees)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (trees)))) -> (((1 <= ((@fst Z Z) ((Znth i trees inhabitant)))) /\ (((@fst Z Z) ((Znth i trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth i trees inhabitant)))) /\ (((@snd Z Z) ((Znth i trees inhabitant))) <= 1000000000))))) (PreH5 : (Pre trees )) (PreH6 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@fst Z Z) ((Znth i trees inhabitant))) = (Znth i positions 0)) /\ (((@snd Z Z) ((Znth i trees inhabitant))) = (Znth i heights 0))))),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0)))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n - 1 )) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= (1 + 1 )) ”
  &&  “ (PrefixFellingState trees 1 (Znth 0 positions 0) 2 ) ”
  &&  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
) \/
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (n: Z)  `(Inhabited (Z * Z)) (PreH1 : (n > 2)) (PreH2 : (1 <= ((@Zlength (Z * Z)) (trees)))) (PreH3 : (((@Zlength (Z * Z)) (trees)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (trees)))) -> (((1 <= ((@fst Z Z) ((Znth i trees inhabitant)))) /\ (((@fst Z Z) ((Znth i trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth i trees inhabitant)))) /\ (((@snd Z Z) ((Znth i trees inhabitant))) <= 1000000000))))) (PreH5 : (Pre trees )) (PreH6 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@fst Z Z) ((Znth i trees inhabitant))) = (Znth i positions 0)) /\ (((@snd Z Z) ((Znth i trees inhabitant))) = (Znth i heights 0))))),
  TT && emp 
|--
  “ (PrefixFellingState trees 1 (Znth 0 positions 0) 2 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (n: Z)  `(Inhabited (Z * Z)) (PreH1 : (n > 2)) (PreH2 : (1 <= ((@Zlength (Z * Z)) (trees)))) (PreH3 : (((@Zlength (Z * Z)) (trees)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (trees)))) -> (((1 <= ((@fst Z Z) ((Znth i trees inhabitant)))) /\ (((@fst Z Z) ((Znth i trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth i trees inhabitant)))) /\ (((@snd Z Z) ((Znth i trees inhabitant))) <= 1000000000))))) (PreH5 : (Pre trees )) (PreH6 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@fst Z Z) ((Znth i trees inhabitant))) = (Znth i positions 0)) /\ (((@snd Z Z) ((Znth i trees inhabitant))) = (Znth i heights 0))))),
  (PrefixFellingState trees 1 (Znth 0 positions 0) 2 )
.

Definition solver_entail_wit_2_1 :=
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) > occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0)))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ (2 <= (answer + 1 )) ”
  &&  “ ((answer + 1 ) <= ((i + 1 ) + 1 )) ”
  &&  “ (PrefixFellingState trees (i + 1 ) (Znth i positions 0) (answer + 1 ) ) ”
  &&  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
) \/
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) > occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  TT && emp 
|--
  “ (PrefixFellingState trees (i + 1 ) (Znth i positions 0) (answer + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) > occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (PrefixFellingState trees (i + 1 ) (Znth i positions 0) (answer + 1 ) )
.

Definition solver_entail_wit_2_2 :=
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
|--
  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0)))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ (2 <= (answer + 1 )) ”
  &&  “ ((answer + 1 ) <= ((i + 1 ) + 1 )) ”
  &&  “ (PrefixFellingState trees (i + 1 ) ((Znth i positions 0) + (Znth i heights 0) ) (answer + 1 ) ) ”
  &&  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
) \/
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  TT && emp 
|--
  “ (PrefixFellingState trees (i + 1 ) ((Znth i positions 0) + (Znth i heights 0) ) (answer + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (PrefixFellingState trees (i + 1 ) ((Znth i positions 0) + (Znth i heights 0) ) (answer + 1 ) )
.

Definition solver_entail_wit_2_3 :=
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) >= (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0)))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ (2 <= answer) ”
  &&  “ (answer <= ((i + 1 ) + 1 )) ”
  &&  “ (PrefixFellingState trees (i + 1 ) (Znth i positions 0) answer ) ”
  &&  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
) \/
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) >= (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  TT && emp 
|--
  “ (PrefixFellingState trees (i + 1 ) (Znth i positions 0) answer ) ”
  &&  emp
).

Definition solver_entail_wit_2_3_split_goal_1 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) >= (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (PrefixFellingState trees (i + 1 ) (Znth i positions 0) answer )
.

Definition solver_return_wit_1 :=
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (positions)) = n)) (PreH6 : (((@Zlength Z) (heights)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH8 : (Pre trees )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1 ))) (PreH14 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ (Spec trees answer ) ”
  &&  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
) \/
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (positions)) = n)) (PreH6 : (((@Zlength Z) (heights)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH8 : (Pre trees )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1 ))) (PreH14 : (PrefixFellingState trees i occupied answer )),
  TT && emp 
|--
  “ (Spec trees answer ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (positions)) = n)) (PreH6 : (((@Zlength Z) (heights)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH8 : (Pre trees )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1 ))) (PreH14 : (PrefixFellingState trees i occupied answer )),
  (Spec trees answer )
.

Definition solver_return_wit_2 :=
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z)  `(Inhabited (Z * Z)) (PreH1 : (n <= 2)) (PreH2 : (1 <= ((@Zlength (Z * Z)) (trees)))) (PreH3 : (((@Zlength (Z * Z)) (trees)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (trees)))) -> (((1 <= ((@fst Z Z) ((Znth i trees inhabitant)))) /\ (((@fst Z Z) ((Znth i trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth i trees inhabitant)))) /\ (((@snd Z Z) ((Znth i trees inhabitant))) <= 1000000000))))) (PreH5 : (Pre trees )) (PreH6 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@fst Z Z) ((Znth i trees inhabitant))) = (Znth i positions 0)) /\ (((@snd Z Z) ((Znth i trees inhabitant))) = (Znth i heights 0))))),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ (Spec trees n ) ”
  &&  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
) \/
(
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (n: Z)  `(Inhabited (Z * Z)) (PreH1 : (n <= 2)) (PreH2 : (1 <= ((@Zlength (Z * Z)) (trees)))) (PreH3 : (((@Zlength (Z * Z)) (trees)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (trees)))) -> (((1 <= ((@fst Z Z) ((Znth i trees inhabitant)))) /\ (((@fst Z Z) ((Znth i trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth i trees inhabitant)))) /\ (((@snd Z Z) ((Znth i trees inhabitant))) <= 1000000000))))) (PreH5 : (Pre trees )) (PreH6 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@fst Z Z) ((Znth i trees inhabitant))) = (Znth i positions 0)) /\ (((@snd Z Z) ((Znth i trees inhabitant))) = (Znth i heights 0))))),
  TT && emp 
|--
  “ (Spec trees n ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (n: Z)  `(Inhabited (Z * Z)) (PreH1 : (n <= 2)) (PreH2 : (1 <= ((@Zlength (Z * Z)) (trees)))) (PreH3 : (((@Zlength (Z * Z)) (trees)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (trees)))) -> (((1 <= ((@fst Z Z) ((Znth i trees inhabitant)))) /\ (((@fst Z Z) ((Znth i trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth i trees inhabitant)))) /\ (((@snd Z Z) ((Znth i trees inhabitant))) <= 1000000000))))) (PreH5 : (Pre trees )) (PreH6 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@fst Z Z) ((Znth i trees inhabitant))) = (Znth i positions 0)) /\ (((@snd Z Z) ((Znth i trees inhabitant))) = (Znth i heights 0))))),
  (Spec trees n )
.

Definition solver_partial_solve_wit_1 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z)  `(Inhabited (Z * Z)) (PreH1 : (n > 2)) (PreH2 : (1 <= ((@Zlength (Z * Z)) (trees)))) (PreH3 : (((@Zlength (Z * Z)) (trees)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (trees)))) -> (((1 <= ((@fst Z Z) ((Znth i trees inhabitant)))) /\ (((@fst Z Z) ((Znth i trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth i trees inhabitant)))) /\ (((@snd Z Z) ((Znth i trees inhabitant))) <= 1000000000))))) (PreH5 : (Pre trees )) (PreH6 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@fst Z Z) ((Znth i trees inhabitant))) = (Znth i positions 0)) /\ (((@snd Z Z) ((Znth i trees inhabitant))) = (Znth i heights 0))))),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ (n > 2) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (((@Zlength (Z * Z)) (trees)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (trees)))) -> (((1 <= ((@fst Z Z) ((Znth i trees inhabitant)))) /\ (((@fst Z Z) ((Znth i trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth i trees inhabitant)))) /\ (((@snd Z Z) ((Znth i trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@fst Z Z) ((Znth i trees inhabitant))) = (Znth i positions 0)) /\ (((@snd Z Z) ((Znth i trees inhabitant))) = (Znth i heights 0)))) ”
  &&  (((x + (0 * sizeof(INT64)))) # Int64  |-> (Znth 0 positions 0))
  **  (Int64Array.missing_i x 0 0 n positions )
  **  (Int64Array.full h n heights )
.

Definition solver_partial_solve_wit_2 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (positions)) = n)) (PreH6 : (((@Zlength Z) (heights)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH8 : (Pre trees )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1 ))) (PreH14 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0)))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (2 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (PrefixFellingState trees i occupied answer ) ”
  &&  (((x + (i * sizeof(INT64)))) # Int64  |-> (Znth i positions 0))
  **  (Int64Array.missing_i x i 0 n positions )
  **  (Int64Array.full h n heights )
.

Definition solver_partial_solve_wit_3 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (positions)) = n)) (PreH6 : (((@Zlength Z) (heights)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH8 : (Pre trees )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1 ))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1 ))) (PreH14 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0)))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (2 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (PrefixFellingState trees i occupied answer ) ”
  &&  (((h + (i * sizeof(INT64)))) # Int64  |-> (Znth i heights 0))
  **  (Int64Array.missing_i h i 0 n heights )
  **  (Int64Array.full x n positions )
.

Definition solver_partial_solve_wit_4 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) > occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
|--
  “ (((Znth i positions 0) - (Znth i heights 0) ) > occupied) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0)))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (2 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (PrefixFellingState trees i occupied answer ) ”
  &&  (((x + (i * sizeof(INT64)))) # Int64  |-> (Znth i positions 0))
  **  (Int64Array.missing_i x i 0 n positions )
  **  (Int64Array.full h n heights )
.

Definition solver_partial_solve_wit_5 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
|--
  “ (((Znth i positions 0) - (Znth i heights 0) ) <= occupied) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0)))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (2 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (PrefixFellingState trees i occupied answer ) ”
  &&  (((x + (i * sizeof(INT64)))) # Int64  |-> (Znth i positions 0))
  **  (Int64Array.missing_i x i 0 n positions )
  **  (Int64Array.full h n heights )
.

Definition solver_partial_solve_wit_6 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ (((Znth i positions 0) - (Znth i heights 0) ) <= occupied) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0)))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (2 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (PrefixFellingState trees i occupied answer ) ”
  &&  (((h + (i * sizeof(INT64)))) # Int64  |-> (Znth i heights 0))
  **  (Int64Array.missing_i h i 0 n heights )
  **  (Int64Array.full x n positions )
.

Definition solver_partial_solve_wit_7 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (positions)) = n)) (PreH7 : (((@Zlength Z) (heights)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH9 : (Pre trees )) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1 ))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1 ))) (PreH15 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full h n heights )
  **  (Int64Array.full x n positions )
|--
  “ (((Znth i positions 0) - (Znth i heights 0) ) <= occupied) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0)))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (2 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (PrefixFellingState trees i occupied answer ) ”
  &&  (((x + ((i + 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (i + 1 ) positions 0))
  **  (Int64Array.missing_i x (i + 1 ) 0 n positions )
  **  (Int64Array.full h n heights )
.

Definition solver_partial_solve_wit_8 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0)) ”
  &&  “ (((Znth i positions 0) - (Znth i heights 0) ) <= occupied) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0)))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (2 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (PrefixFellingState trees i occupied answer ) ”
  &&  (((x + (i * sizeof(INT64)))) # Int64  |-> (Znth i positions 0))
  **  (Int64Array.missing_i x i 0 n positions )
  **  (Int64Array.full h n heights )
.

Definition solver_partial_solve_wit_9 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ (((Znth i positions 0) + (Znth i heights 0) ) < (Znth (i + 1 ) positions 0)) ”
  &&  “ (((Znth i positions 0) - (Znth i heights 0) ) <= occupied) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0)))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (2 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (PrefixFellingState trees i occupied answer ) ”
  &&  (((h + (i * sizeof(INT64)))) # Int64  |-> (Znth i heights 0))
  **  (Int64Array.missing_i h i 0 n heights )
  **  (Int64Array.full x n positions )
.

Definition solver_partial_solve_wit_10 :=
forall (trees: (@list (Z * Z))) (positions: (@list Z)) (heights: (@list Z)) (x: Z) (h: Z) (n: Z) (i: Z) (answer: Z) (occupied: Z)  `(Inhabited (Z * Z)) (PreH1 : (((Znth i positions 0) + (Znth i heights 0) ) >= (Znth (i + 1 ) positions 0))) (PreH2 : (((Znth i positions 0) - (Znth i heights 0) ) <= occupied)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength (Z * Z)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Z) (positions)) = n)) (PreH8 : (((@Zlength Z) (heights)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000))))) (PreH10 : (Pre trees )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1 ))) (PreH16 : (PrefixFellingState trees i occupied answer )),
  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )
|--
  “ (((Znth i positions 0) + (Znth i heights 0) ) >= (Znth (i + 1 ) positions 0)) ”
  &&  “ (((Znth i positions 0) - (Znth i heights 0) ) <= occupied) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((1 <= ((@fst Z Z) ((Znth j trees inhabitant)))) /\ (((@fst Z Z) ((Znth j trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth j trees inhabitant)))) /\ (((@snd Z Z) ((Znth j trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((@fst Z Z) ((Znth j trees inhabitant))) = (Znth j positions 0)) /\ (((@snd Z Z) ((Znth j trees inhabitant))) = (Znth j heights 0)))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (2 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (PrefixFellingState trees i occupied answer ) ”
  &&  (((x + (i * sizeof(INT64)))) # Int64  |-> (Znth i positions 0))
  **  (Int64Array.missing_i x i 0 n positions )
  **  (Int64Array.full h n heights )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.
Axiom proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10.

End VC_Correct.
