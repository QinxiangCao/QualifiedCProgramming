From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_lib.
Local Open Scope sac.

Module Specs.
Module solve.
Definition default : naive_C_Rules.Spec ([i32;  * i32], void)%ctype :=
  fun F =>
ALL (initial: (@list Z)),
HoareFun ([i32;  * i32], void)%ctype
  (fun '((_ as n), (_ as f)) =>
  (“ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (((@Zlength Z) (initial)) = n) ”
  &&  (IntArray.seg f 1 (n + 1 ) initial )))
  (fun '((_ as n), (_ as f)) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ (PrimeIndicatorList n result ) ”
  &&  (IntArray.seg f 1 (n + 1 ) result )))
  F.
End solve.
End Specs.

Module FnPtrSpec.
Module solve.
Definition default : Assertion :=
  func_ptr_spec ( &( "solve" ) ) Specs.solve.default.
End solve.
End FnPtrSpec.

(*----- Function solve -----*)

Definition solve_safety_wit_1 :=
forall (initial: (@list Z)) (n: Z) (f: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (((@Zlength Z) (initial)) = n)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "f" ) )) # Ptr  |-> f)
  **  (IntArray.seg f 1 (n + 1 ) initial )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_2 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg f 1 (n + 1 ) current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_3 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  (IntArray.seg f 1 (n + 1 ) ((@replace_Znth Z) ((i - 1 )) (1) (current)) )
  **  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_4 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  (IntArray.seg f 1 (n + 1 ) ((@replace_Znth Z) ((i - 1 )) (1) (current)) )
  **  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_5 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.seg f 1 (n + 1 ) current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_6 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.seg f 1 (n + 1 ) current )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_7 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  (IntArray.seg f 1 (n + 1 ) ((@replace_Znth Z) ((1 - 1 )) (0) (current)) )
  **  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solve_safety_wit_8 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  (IntArray.seg f 1 (n + 1 ) ((@replace_Znth Z) ((1 - 1 )) (0) (current)) )
  **  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_9 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.seg f 1 (n + 1 ) ((@replace_Znth Z) ((2 - 1 )) (1) (((@replace_Znth Z) ((1 - 1 )) (0) (current)))) )
  **  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solve_safety_wit_10 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveStage n i current )),
  (IntArray.seg f 1 (n + 1 ) current )
  **  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_11 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) current 0) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (SieveStage n i current )),
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.seg f 1 (n + 1 ) current )
  **  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * 2 )) ”
.

Definition solve_safety_wit_12 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) current 0) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (SieveStage n i current )),
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.seg f 1 (n + 1 ) current )
  **  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solve_safety_wit_13 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i ) <= j)) (PreH7 : (j <= (n + i ))) (PreH8 : (SieveMarkState n i j current )),
  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg f 1 (n + 1 ) current )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_14 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i ) <= j)) (PreH7 : (j <= (n + i ))) (PreH8 : (SieveMarkState n i j current )),
  (IntArray.seg f 1 (n + 1 ) ((@replace_Znth Z) ((j - 1 )) (0) (current)) )
  **  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + i )) ”
.

Definition solve_safety_wit_15 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i ) <= j)) (PreH7 : (j <= (n + i ))) (PreH8 : (SieveMarkState n i j current )),
  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg f 1 (n + 1 ) current )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_16 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i ) <= j)) (PreH7 : (j <= (n + i ))) (PreH8 : (SieveMarkState n i j current )),
  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg f 1 (n + 1 ) current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_17 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) current 0) <> 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (SieveStage n i current )),
  (IntArray.seg f 1 (n + 1 ) current )
  **  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_18 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) current 0) <> 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (SieveStage n i current )),
  (IntArray.seg f 1 (n + 1 ) current )
  **  ((( &( "f" ) )) # Ptr  |-> f)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_entail_wit_1 :=
(
forall (initial: (@list Z)) (n: Z) (f: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (((@Zlength Z) (initial)) = n)),
  (IntArray.seg f 1 (n + 1 ) initial )
|--
  EX (current: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (SieveInitPrefix n 1 current ) ”
  &&  (IntArray.seg f 1 (n + 1 ) current )
) \/
(
forall (initial: (@list Z)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (((@Zlength Z) (initial)) = n)),
  TT && emp 
|--
  “ (SieveInitPrefix n 1 initial ) ”
  &&  emp
).

Definition solve_entail_wit_1_split_goal_1 :=
forall (initial: (@list Z)) (n: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (((@Zlength Z) (initial)) = n)),
  (SieveInitPrefix n 1 initial )
.

Definition solve_entail_wit_2 :=
(
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  (IntArray.seg f 1 (n + 1 ) ((@replace_Znth Z) ((i - 1 )) (1) (current)) )
|--
  EX (current_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (SieveInitPrefix n (i + 1 ) current_2 ) ”
  &&  (IntArray.seg f 1 (n + 1 ) current_2 )
) \/
(
forall (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  TT && emp 
|--
  “ (SieveInitPrefix n (i + 1 ) ((@replace_Znth Z) ((i - 1 )) (1) (current)) ) ”
  &&  emp
).

Definition solve_entail_wit_2_split_goal_1 :=
forall (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  (SieveInitPrefix n (i + 1 ) ((@replace_Znth Z) ((i - 1 )) (1) (current)) )
.

Definition solve_entail_wit_3 :=
(
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  (IntArray.seg f 1 (n + 1 ) ((@replace_Znth Z) ((2 - 1 )) (1) (((@replace_Znth Z) ((1 - 1 )) (0) (current)))) )
|--
  EX (current_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= (n + 1 )) ”
  &&  “ (SieveStage n 2 current_2 ) ”
  &&  (IntArray.seg f 1 (n + 1 ) current_2 )
) \/
(
forall (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  TT && emp 
|--
  “ (SieveStage n 2 ((@replace_Znth Z) ((2 - 1 )) (1) (((@replace_Znth Z) ((1 - 1 )) (0) (current)))) ) ”
  &&  emp
).

Definition solve_entail_wit_3_split_goal_1 :=
forall (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  (SieveStage n 2 ((@replace_Znth Z) ((2 - 1 )) (1) (((@replace_Znth Z) ((1 - 1 )) (0) (current)))) )
.

Definition solve_entail_wit_4 :=
(
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) current 0) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (SieveStage n i current )),
  (IntArray.seg f 1 (n + 1 ) current )
|--
  EX (current_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((2 * i ) <= (i * 2 )) ”
  &&  “ ((i * 2 ) <= (n + i )) ”
  &&  “ (SieveMarkState n i (i * 2 ) current_2 ) ”
  &&  (IntArray.seg f 1 (n + 1 ) current_2 )
) \/
(
forall (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) current 0) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (SieveStage n i current )),
  TT && emp 
|--
  “ (SieveMarkState n i (i * 2 ) current ) ”
  &&  emp
).

Definition solve_entail_wit_4_split_goal_1 :=
forall (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) current 0) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (SieveStage n i current )),
  (SieveMarkState n i (i * 2 ) current )
.

Definition solve_entail_wit_5 :=
(
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i ) <= j)) (PreH7 : (j <= (n + i ))) (PreH8 : (SieveMarkState n i j current )),
  (IntArray.seg f 1 (n + 1 ) ((@replace_Znth Z) ((j - 1 )) (0) (current)) )
|--
  EX (current_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((2 * i ) <= (j + i )) ”
  &&  “ ((j + i ) <= (n + i )) ”
  &&  “ (SieveMarkState n i (j + i ) current_2 ) ”
  &&  (IntArray.seg f 1 (n + 1 ) current_2 )
) \/
(
forall (n: Z) (current: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i ) <= j)) (PreH7 : (j <= (n + i ))) (PreH8 : (SieveMarkState n i j current )),
  TT && emp 
|--
  “ (SieveMarkState n i (j + i ) ((@replace_Znth Z) ((j - 1 )) (0) (current)) ) ”
  &&  emp
).

Definition solve_entail_wit_5_split_goal_1 :=
forall (n: Z) (current: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i ) <= j)) (PreH7 : (j <= (n + i ))) (PreH8 : (SieveMarkState n i j current )),
  (SieveMarkState n i (j + i ) ((@replace_Znth Z) ((j - 1 )) (0) (current)) )
.

Definition solve_entail_wit_6_1 :=
(
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i ) <= j)) (PreH7 : (j <= (n + i ))) (PreH8 : (SieveMarkState n i j current )),
  (IntArray.seg f 1 (n + 1 ) current )
|--
  EX (current_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (2 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (SieveStage n (i + 1 ) current_2 ) ”
  &&  (IntArray.seg f 1 (n + 1 ) current_2 )
) \/
(
forall (n: Z) (current: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i ) <= j)) (PreH7 : (j <= (n + i ))) (PreH8 : (SieveMarkState n i j current )),
  TT && emp 
|--
  “ (SieveStage n (i + 1 ) current ) ”
  &&  emp
).

Definition solve_entail_wit_6_1_split_goal_1 :=
forall (n: Z) (current: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i ) <= j)) (PreH7 : (j <= (n + i ))) (PreH8 : (SieveMarkState n i j current )),
  (SieveStage n (i + 1 ) current )
.

Definition solve_entail_wit_6_2 :=
(
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) current 0) <> 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (SieveStage n i current )),
  (IntArray.seg f 1 (n + 1 ) current )
|--
  EX (current_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (2 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (SieveStage n (i + 1 ) current_2 ) ”
  &&  (IntArray.seg f 1 (n + 1 ) current_2 )
) \/
(
forall (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) current 0) <> 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (SieveStage n i current )),
  TT && emp 
|--
  “ (SieveStage n (i + 1 ) current ) ”
  &&  emp
).

Definition solve_entail_wit_6_2_split_goal_1 :=
forall (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : ((Znth (i - 1 ) current 0) <> 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1 ))) (PreH7 : (SieveStage n i current )),
  (SieveStage n (i + 1 ) current )
.

Definition solve_return_wit_1 :=
(
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveStage n i current )),
  (IntArray.seg f 1 (n + 1 ) current )
|--
  EX (result: (@list Z)) ,
  “ (PrimeIndicatorList n result ) ”
  &&  (IntArray.seg f 1 (n + 1 ) result )
) \/
(
forall (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveStage n i current )),
  TT && emp 
|--
  “ (PrimeIndicatorList n current ) ”
  &&  emp
).

Definition solve_return_wit_1_split_goal_1 :=
forall (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveStage n i current )),
  (PrimeIndicatorList n current )
.

Definition solve_partial_solve_wit_1 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  (IntArray.seg f 1 (n + 1 ) current )
|--
  “ (i <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (SieveInitPrefix n i current ) ”
  &&  (((f + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i f i 1 (n + 1 ) current )
.

Definition solve_partial_solve_wit_2 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  (IntArray.seg f 1 (n + 1 ) current )
|--
  “ (i > n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (SieveInitPrefix n i current ) ”
  &&  (((f + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i f 1 1 (n + 1 ) current )
.

Definition solve_partial_solve_wit_3 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveInitPrefix n i current )),
  (IntArray.seg f 1 (n + 1 ) ((@replace_Znth Z) ((1 - 1 )) (0) (current)) )
|--
  “ (i > n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (SieveInitPrefix n i current ) ”
  &&  (((f + (2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i f 2 1 (n + 1 ) ((@replace_Znth Z) ((1 - 1 )) (0) (current)) )
.

Definition solve_partial_solve_wit_4 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (SieveStage n i current )),
  (IntArray.seg f 1 (n + 1 ) current )
|--
  “ (i <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= (n + 1 )) ”
  &&  “ (SieveStage n i current ) ”
  &&  (((f + (i * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) current 0))
  **  (IntArray.missing_i f i 1 (n + 1 ) current )
.

Definition solve_partial_solve_wit_5 :=
forall (n: Z) (f: Z) (current: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i ) <= j)) (PreH7 : (j <= (n + i ))) (PreH8 : (SieveMarkState n i j current )),
  (IntArray.seg f 1 (n + 1 ) current )
|--
  “ (j <= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (2 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((2 * i ) <= j) ”
  &&  “ (j <= (n + i )) ”
  &&  “ (SieveMarkState n i j current ) ”
  &&  (((f + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i f j 1 (n + 1 ) current )
.

Module Type VC_Correct.


Axiom proof_of_solve_safety_wit_1 : solve_safety_wit_1.
Axiom proof_of_solve_safety_wit_2 : solve_safety_wit_2.
Axiom proof_of_solve_safety_wit_3 : solve_safety_wit_3.
Axiom proof_of_solve_safety_wit_4 : solve_safety_wit_4.
Axiom proof_of_solve_safety_wit_5 : solve_safety_wit_5.
Axiom proof_of_solve_safety_wit_6 : solve_safety_wit_6.
Axiom proof_of_solve_safety_wit_7 : solve_safety_wit_7.
Axiom proof_of_solve_safety_wit_8 : solve_safety_wit_8.
Axiom proof_of_solve_safety_wit_9 : solve_safety_wit_9.
Axiom proof_of_solve_safety_wit_10 : solve_safety_wit_10.
Axiom proof_of_solve_safety_wit_11 : solve_safety_wit_11.
Axiom proof_of_solve_safety_wit_12 : solve_safety_wit_12.
Axiom proof_of_solve_safety_wit_13 : solve_safety_wit_13.
Axiom proof_of_solve_safety_wit_14 : solve_safety_wit_14.
Axiom proof_of_solve_safety_wit_15 : solve_safety_wit_15.
Axiom proof_of_solve_safety_wit_16 : solve_safety_wit_16.
Axiom proof_of_solve_safety_wit_17 : solve_safety_wit_17.
Axiom proof_of_solve_safety_wit_18 : solve_safety_wit_18.
Axiom proof_of_solve_entail_wit_1 : solve_entail_wit_1.
Axiom proof_of_solve_entail_wit_2 : solve_entail_wit_2.
Axiom proof_of_solve_entail_wit_3 : solve_entail_wit_3.
Axiom proof_of_solve_entail_wit_4 : solve_entail_wit_4.
Axiom proof_of_solve_entail_wit_5 : solve_entail_wit_5.
Axiom proof_of_solve_entail_wit_6_1 : solve_entail_wit_6_1.
Axiom proof_of_solve_entail_wit_6_2 : solve_entail_wit_6_2.
Axiom proof_of_solve_return_wit_1 : solve_return_wit_1.
Axiom proof_of_solve_partial_solve_wit_1 : solve_partial_solve_wit_1.
Axiom proof_of_solve_partial_solve_wit_2 : solve_partial_solve_wit_2.
Axiom proof_of_solve_partial_solve_wit_3 : solve_partial_solve_wit_3.
Axiom proof_of_solve_partial_solve_wit_4 : solve_partial_solve_wit_4.
Axiom proof_of_solve_partial_solve_wit_5 : solve_partial_solve_wit_5.

End VC_Correct.
