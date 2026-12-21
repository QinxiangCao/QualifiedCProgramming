From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2141 Require Import abacus_revision_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2141 Require Import abacus_revision_c_program_spec.
Import abacus_revision_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2141.abacus_revision_lib.
Local Open Scope sac_scope.

(*----- Function abacus_has_sum -----*)

Definition abacus_has_sum_safety_wit_1 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= target)) (PreH4 : (target <= 10000)) (PreH5 : (AbacusValues l )),
  ((( &( "found" ) )) # Bool  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition abacus_has_sum_safety_wit_2 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= target)) (PreH4 : (target <= 10000)) (PreH5 : (AbacusValues l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "found" ) )) # Bool  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition abacus_has_sum_safety_wit_3 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (found: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= found)) (PreH9 : (found <= 1)) (PreH10 : (AbacusValues l )) (PreH11 : ((found = 1) <-> (PairSumBefore l target i 0 ))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "found" ) )) # Bool  |-> found)
  **  (IntArray.full a n l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition abacus_has_sum_safety_wit_4 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (found: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= found)) (PreH9 : (found <= 1)) (PreH10 : (AbacusValues l )) (PreH11 : ((found = 1) <-> (PairSumBefore l target i 0 ))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "found" ) )) # Bool  |-> found)
  **  (IntArray.full a n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition abacus_has_sum_safety_wit_5 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (j < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= found)) (PreH11 : (found <= 1)) (PreH12 : (AbacusValues l )) (PreH13 : ((found = 1) <-> (PairSumBefore l target i j ))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "found" ) )) # Bool  |-> found)
|--
  “ (((Znth i l 0) + (Znth j l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i l 0) + (Znth j l 0) )) ”
) \/
(
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (j < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= found)) (PreH11 : (found <= 1)) (PreH12 : (AbacusValues l )) (PreH13 : ((found = 1) <-> (PairSumBefore l target i j ))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "found" ) )) # Bool  |-> found)
|--
  “ (((Znth i l 0) + (Znth j l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i l 0) + (Znth j l 0) )) ”
).

Definition abacus_has_sum_safety_wit_5_split_goal_1 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (j < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= found)) (PreH11 : (found <= 1)) (PreH12 : (AbacusValues l )) (PreH13 : ((found = 1) <-> (PairSumBefore l target i j ))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "found" ) )) # Bool  |-> found)
|--
  “ (((Znth i l 0) + (Znth j l 0) ) <= INT_MAX) ”
.

Definition abacus_has_sum_safety_wit_5_split_goal_2 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (j < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= found)) (PreH11 : (found <= 1)) (PreH12 : (AbacusValues l )) (PreH13 : ((found = 1) <-> (PairSumBefore l target i j ))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "found" ) )) # Bool  |-> found)
|--
  “ ((INT_MIN) <= ((Znth i l 0) + (Znth j l 0) )) ”
.

Definition abacus_has_sum_safety_wit_6 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (((Znth i l 0) + (Znth j l 0) ) = target)) (PreH2 : (j < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= target)) (PreH6 : (target <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= found)) (PreH12 : (found <= 1)) (PreH13 : (AbacusValues l )) (PreH14 : ((found = 1) <-> (PairSumBefore l target i j ))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "found" ) )) # Bool  |-> found)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition abacus_has_sum_safety_wit_7 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (((Znth i l 0) + (Znth j l 0) ) = target)) (PreH2 : (j < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= target)) (PreH6 : (target <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= found)) (PreH12 : (found <= 1)) (PreH13 : (AbacusValues l )) (PreH14 : ((found = 1) <-> (PairSumBefore l target i j ))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "found" ) )) # Bool  |-> 1)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition abacus_has_sum_safety_wit_8 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (((Znth i l 0) + (Znth j l 0) ) = target)) (PreH2 : (j < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= target)) (PreH6 : (target <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= found)) (PreH12 : (found <= 1)) (PreH13 : (AbacusValues l )) (PreH14 : ((found = 1) <-> (PairSumBefore l target i j ))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "found" ) )) # Bool  |-> 1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition abacus_has_sum_safety_wit_9 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (((Znth i l 0) + (Znth j l 0) ) <> target)) (PreH2 : (j < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= target)) (PreH6 : (target <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= found)) (PreH12 : (found <= 1)) (PreH13 : (AbacusValues l )) (PreH14 : ((found = 1) <-> (PairSumBefore l target i j ))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "found" ) )) # Bool  |-> found)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition abacus_has_sum_safety_wit_10 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (((Znth i l 0) + (Znth j l 0) ) <> target)) (PreH2 : (j < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= target)) (PreH6 : (target <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= found)) (PreH12 : (found <= 1)) (PreH13 : (AbacusValues l )) (PreH14 : ((found = 1) <-> (PairSumBefore l target i j ))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "found" ) )) # Bool  |-> found)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition abacus_has_sum_safety_wit_11 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (j >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= found)) (PreH11 : (found <= 1)) (PreH12 : (AbacusValues l )) (PreH13 : ((found = 1) <-> (PairSumBefore l target i j ))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "found" ) )) # Bool  |-> found)
  **  (IntArray.full a n l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition abacus_has_sum_safety_wit_12 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (j >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= found)) (PreH11 : (found <= 1)) (PreH12 : (AbacusValues l )) (PreH13 : ((found = 1) <-> (PairSumBefore l target i j ))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "found" ) )) # Bool  |-> found)
  **  (IntArray.full a n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition abacus_has_sum_entail_wit_1 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= target)) (PreH4 : (target <= 10000)) (PreH5 : (AbacusValues l )),
  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "found" ) )) # Bool  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  (IntArray.full a n l )
|--
  EX (i: Z)  (found: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= target) ”
  &&  “ (target <= 10000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= found) ”
  &&  “ (found <= 1) ”
  &&  “ (AbacusValues l ) ”
  &&  “ ((found = 1) <-> (PairSumBefore l target i 0 )) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "found" ) )) # Bool  |-> found)
  **  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (target: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (AbacusValues l )),
  TT && emp 
|--
  “ ((0 = 1) <-> (PairSumBefore l target 0 0 )) ”
  &&  emp
).

Definition abacus_has_sum_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (target: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (AbacusValues l )),
  ((0 = 1) <-> (PairSumBefore l target 0 0 ))
.

Definition abacus_has_sum_entail_wit_2 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (found: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= found)) (PreH9 : (found <= 1)) (PreH10 : (AbacusValues l )) (PreH11 : ((found = 1) <-> (PairSumBefore l target i 0 ))),
  ((( &( "j" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "found" ) )) # Bool  |-> found)
  **  (IntArray.full a n l )
|--
  EX (i_2: Z)  (j: Z)  (found_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= target) ”
  &&  “ (target <= 10000) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ ((i_2 + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= found_2) ”
  &&  “ (found_2 <= 1) ”
  &&  “ (AbacusValues l ) ”
  &&  “ ((found_2 = 1) <-> (PairSumBefore l target i_2 j )) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "found" ) )) # Bool  |-> found_2)
  **  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (target: Z) (i: Z) (found: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= target)) (PreH6 : (target <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= found)) (PreH10 : (found <= 1)) (PreH11 : (AbacusValues l )) (PreH12 : ((found = 1) <-> (PairSumBefore l target i 0 ))),
  TT && emp 
|--
  “ ((found = 1) <-> (PairSumBefore l target i (i + 1 ) )) ”
  &&  emp
).

Definition abacus_has_sum_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (target: Z) (i: Z) (found: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= target)) (PreH6 : (target <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= found)) (PreH10 : (found <= 1)) (PreH11 : (AbacusValues l )) (PreH12 : ((found = 1) <-> (PairSumBefore l target i 0 ))),
  ((found = 1) <-> (PairSumBefore l target i (i + 1 ) ))
.

Definition abacus_has_sum_entail_wit_3_1 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (((Znth i l 0) + (Znth j l 0) ) = target)) (PreH2 : (j < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= target)) (PreH6 : (target <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= found)) (PreH12 : (found <= 1)) (PreH13 : (AbacusValues l )) (PreH14 : ((found = 1) <-> (PairSumBefore l target i j ))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "found" ) )) # Bool  |-> 1)
|--
  EX (i_2: Z)  (j_2: Z)  (found_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= target) ”
  &&  “ (target <= 10000) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ ((i_2 + 1 ) <= j_2) ”
  &&  “ (j_2 <= n) ”
  &&  “ (0 <= found_2) ”
  &&  “ (found_2 <= 1) ”
  &&  “ (AbacusValues l ) ”
  &&  “ ((found_2 = 1) <-> (PairSumBefore l target i_2 j_2 )) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  ((( &( "found" ) )) # Bool  |-> found_2)
  **  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (((Znth i l 0) + (Znth j l 0) ) = target)) (PreH3 : (j < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= target)) (PreH7 : (target <= 10000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : ((i + 1 ) <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= found)) (PreH13 : (found <= 1)) (PreH14 : (AbacusValues l )) (PreH15 : ((found = 1) <-> (PairSumBefore l target i j ))),
  TT && emp 
|--
  “ ((1 = 1) <-> (PairSumBefore l target i (j + 1 ) )) ”
  &&  emp
).

Definition abacus_has_sum_entail_wit_3_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (((Znth i l 0) + (Znth j l 0) ) = target)) (PreH3 : (j < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= target)) (PreH7 : (target <= 10000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : ((i + 1 ) <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= found)) (PreH13 : (found <= 1)) (PreH14 : (AbacusValues l )) (PreH15 : ((found = 1) <-> (PairSumBefore l target i j ))),
  ((1 = 1) <-> (PairSumBefore l target i (j + 1 ) ))
.

Definition abacus_has_sum_entail_wit_3_2 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (((Znth i l 0) + (Znth j l 0) ) <> target)) (PreH2 : (j < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= target)) (PreH6 : (target <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= found)) (PreH12 : (found <= 1)) (PreH13 : (AbacusValues l )) (PreH14 : ((found = 1) <-> (PairSumBefore l target i j ))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "found" ) )) # Bool  |-> found)
|--
  EX (i_2: Z)  (j_2: Z)  (found_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= target) ”
  &&  “ (target <= 10000) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ ((i_2 + 1 ) <= j_2) ”
  &&  “ (j_2 <= n) ”
  &&  “ (0 <= found_2) ”
  &&  “ (found_2 <= 1) ”
  &&  “ (AbacusValues l ) ”
  &&  “ ((found_2 = 1) <-> (PairSumBefore l target i_2 j_2 )) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  ((( &( "found" ) )) # Bool  |-> found_2)
  **  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (((Znth i l 0) + (Znth j l 0) ) <> target)) (PreH3 : (j < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= target)) (PreH7 : (target <= 10000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : ((i + 1 ) <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= found)) (PreH13 : (found <= 1)) (PreH14 : (AbacusValues l )) (PreH15 : ((found = 1) <-> (PairSumBefore l target i j ))),
  TT && emp 
|--
  “ ((found = 1) <-> (PairSumBefore l target i (j + 1 ) )) ”
  &&  emp
).

Definition abacus_has_sum_entail_wit_3_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (((Znth i l 0) + (Znth j l 0) ) <> target)) (PreH3 : (j < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= target)) (PreH7 : (target <= 10000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : ((i + 1 ) <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= found)) (PreH13 : (found <= 1)) (PreH14 : (AbacusValues l )) (PreH15 : ((found = 1) <-> (PairSumBefore l target i j ))),
  ((found = 1) <-> (PairSumBefore l target i (j + 1 ) ))
.

Definition abacus_has_sum_entail_wit_4 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (j >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= found)) (PreH11 : (found <= 1)) (PreH12 : (AbacusValues l )) (PreH13 : ((found = 1) <-> (PairSumBefore l target i j ))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "found" ) )) # Bool  |-> found)
  **  (IntArray.full a n l )
|--
  EX (i_2: Z)  (found_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= target) ”
  &&  “ (target <= 10000) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= found_2) ”
  &&  “ (found_2 <= 1) ”
  &&  “ (AbacusValues l ) ”
  &&  “ ((found_2 = 1) <-> (PairSumBefore l target i_2 0 )) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "found" ) )) # Bool  |-> found_2)
  **  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (j >= n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= target)) (PreH6 : (target <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= found)) (PreH12 : (found <= 1)) (PreH13 : (AbacusValues l )) (PreH14 : ((found = 1) <-> (PairSumBefore l target i j ))),
  TT && emp 
|--
  “ ((found = 1) <-> (PairSumBefore l target (i + 1 ) 0 )) ”
  &&  emp
).

Definition abacus_has_sum_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (j >= n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= target)) (PreH6 : (target <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((i + 1 ) <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= found)) (PreH12 : (found <= 1)) (PreH13 : (AbacusValues l )) (PreH14 : ((found = 1) <-> (PairSumBefore l target i j ))),
  ((found = 1) <-> (PairSumBefore l target (i + 1 ) 0 ))
.

Definition abacus_has_sum_return_wit_1 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (found: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= found)) (PreH9 : (found <= 1)) (PreH10 : (AbacusValues l )) (PreH11 : ((found = 1) <-> (PairSumBefore l target i 0 ))),
  (IntArray.full a n l )
|--
  “ (0 <= found) ”
  &&  “ (found <= 1) ”
  &&  “ ((found = 1) <-> (HasTwoSum l target )) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (target: Z) (i: Z) (found: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (i >= n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= target)) (PreH6 : (target <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= found)) (PreH10 : (found <= 1)) (PreH11 : (AbacusValues l )) (PreH12 : ((found = 1) <-> (PairSumBefore l target i 0 ))),
  TT && emp 
|--
  “ ((found = 1) <-> (HasTwoSum l target )) ”
  &&  emp
).

Definition abacus_has_sum_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (target: Z) (i: Z) (found: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (i >= n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= target)) (PreH6 : (target <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= found)) (PreH10 : (found <= 1)) (PreH11 : (AbacusValues l )) (PreH12 : ((found = 1) <-> (PairSumBefore l target i 0 ))),
  ((found = 1) <-> (HasTwoSum l target ))
.

Definition abacus_has_sum_partial_solve_wit_1 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (j < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= found)) (PreH11 : (found <= 1)) (PreH12 : (AbacusValues l )) (PreH13 : ((found = 1) <-> (PairSumBefore l target i j ))),
  (IntArray.full a n l )
|--
  “ (j < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= target) ”
  &&  “ (target <= 10000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= found) ”
  &&  “ (found <= 1) ”
  &&  “ (AbacusValues l ) ”
  &&  “ ((found = 1) <-> (PairSumBefore l target i j )) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
.

Definition abacus_has_sum_partial_solve_wit_2 :=
forall (l: (@list Z)) (a: Z) (n: Z) (target: Z) (i: Z) (j: Z) (found: Z)  (PreH1 : (j < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= target)) (PreH5 : (target <= 10000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= found)) (PreH11 : (found <= 1)) (PreH12 : (AbacusValues l )) (PreH13 : ((found = 1) <-> (PairSumBefore l target i j ))),
  (IntArray.full a n l )
|--
  “ (j < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= target) ”
  &&  “ (target <= 10000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= found) ”
  &&  “ (found <= 1) ”
  &&  “ (AbacusValues l ) ”
  &&  “ ((found = 1) <-> (PairSumBefore l target i j )) ”
  &&  (((a + (j * sizeof(INT)))) # Int  |-> (Znth j l 0))
  **  (IntArray.missing_i a j 0 n l )
.

(*----- Function abacus -----*)

Definition abacus_safety_wit_1 :=
forall (l: (@list Z)) (a: Z) (n: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@NoDup Z) l )) (PreH4 : (AbacusValues l )),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition abacus_safety_wit_2 :=
forall (l: (@list Z)) (a: Z) (n: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@NoDup Z) l )) (PreH4 : (AbacusValues l )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition abacus_safety_wit_3 :=
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH5 : (k < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= k)) (PreH12 : (answer = (AbacusCount (l) (k)))) (PreH13 : ((@NoDup Z) l )) (PreH14 : (AbacusValues l )),
  (IntArray.full a n l )
  **  ((( &( "found" ) )) # Bool  |-> 1)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((answer + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 1 )) ”
.

Definition abacus_safety_wit_4 :=
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH5 : (k < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= k)) (PreH12 : (answer = (AbacusCount (l) (k)))) (PreH13 : ((@NoDup Z) l )) (PreH14 : (AbacusValues l )),
  (IntArray.full a n l )
  **  ((( &( "found" ) )) # Bool  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((answer + 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 0 )) ”
.

Definition abacus_safety_wit_5 :=
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH5 : (k < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= k)) (PreH12 : (answer = (AbacusCount (l) (k)))) (PreH13 : ((@NoDup Z) l )) (PreH14 : (AbacusValues l )),
  (IntArray.full a n l )
  **  ((( &( "found" ) )) # Bool  |-> 1)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition abacus_safety_wit_6 :=
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH5 : (k < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= k)) (PreH12 : (answer = (AbacusCount (l) (k)))) (PreH13 : ((@NoDup Z) l )) (PreH14 : (AbacusValues l )),
  (IntArray.full a n l )
  **  ((( &( "found" ) )) # Bool  |-> 1)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition abacus_safety_wit_7 :=
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH5 : (k < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= k)) (PreH12 : (answer = (AbacusCount (l) (k)))) (PreH13 : ((@NoDup Z) l )) (PreH14 : (AbacusValues l )),
  (IntArray.full a n l )
  **  ((( &( "found" ) )) # Bool  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 0 ))
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition abacus_safety_wit_8 :=
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH5 : (k < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= k)) (PreH12 : (answer = (AbacusCount (l) (k)))) (PreH13 : ((@NoDup Z) l )) (PreH14 : (AbacusValues l )),
  (IntArray.full a n l )
  **  ((( &( "found" ) )) # Bool  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 0 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition abacus_entail_wit_1 :=
(
forall (l: (@list Z)) (a: Z) (n: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@NoDup Z) l )) (PreH4 : (AbacusValues l )),
  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n l )
|--
  EX (k: Z)  (answer: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= k) ”
  &&  “ (answer = (AbacusCount (l) (k))) ”
  &&  “ ((@NoDup Z) l ) ”
  &&  “ (AbacusValues l ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((@NoDup Z) l )) (PreH5 : (AbacusValues l )),
  TT && emp 
|--
  “ ((AbacusCount (l) (0)) <= 0) ”
  &&  “ (0 <= (AbacusCount (l) (0))) ”
  &&  “ (0 = (AbacusCount (l) (0))) ”
  &&  “ (0 = (AbacusCount (l) (0))) ”
  &&  “ (0 = (AbacusCount (l) (0))) ”
  &&  emp
).

Definition abacus_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((@NoDup Z) l )) (PreH5 : (AbacusValues l )),
  ((AbacusCount (l) (0)) <= 0)
.

Definition abacus_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((@NoDup Z) l )) (PreH5 : (AbacusValues l )),
  (0 <= (AbacusCount (l) (0)))
.

Definition abacus_entail_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((@NoDup Z) l )) (PreH5 : (AbacusValues l )),
  (0 = (AbacusCount (l) (0)))
.

Definition abacus_entail_wit_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((@NoDup Z) l )) (PreH5 : (AbacusValues l )),
  (0 = (AbacusCount (l) (0)))
.

Definition abacus_entail_wit_1_split_goal_5 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((@NoDup Z) l )) (PreH5 : (AbacusValues l )),
  (0 = (AbacusCount (l) (0)))
.

Definition abacus_entail_wit_2_1 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH5 : (k < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= k)) (PreH12 : (answer = (AbacusCount (l) (k)))) (PreH13 : ((@NoDup Z) l )) (PreH14 : (AbacusValues l )),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
|--
  EX (k_2: Z)  (answer_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= n) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= k_2) ”
  &&  “ (answer_2 = (AbacusCount (l) (k_2))) ”
  &&  “ ((@NoDup Z) l ) ”
  &&  “ (AbacusValues l ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH6 : (k < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= k)) (PreH13 : (answer = (AbacusCount (l) (k)))) (PreH14 : ((@NoDup Z) l )) (PreH15 : (AbacusValues l )),
  TT && emp 
|--
  “ ((AbacusCount (l) ((k + 1 ))) <= (k + 1 )) ”
  &&  “ (0 <= (AbacusCount (l) ((k + 1 )))) ”
  &&  “ ((answer + 1 ) = (AbacusCount (l) ((k + 1 )))) ”
  &&  “ ((answer + 1 ) = (AbacusCount (l) ((k + 1 )))) ”
  &&  “ ((answer + 1 ) = (AbacusCount (l) ((k + 1 )))) ”
  &&  emp
).

Definition abacus_entail_wit_2_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH6 : (k < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= k)) (PreH13 : (answer = (AbacusCount (l) (k)))) (PreH14 : ((@NoDup Z) l )) (PreH15 : (AbacusValues l )),
  ((AbacusCount (l) ((k + 1 ))) <= (k + 1 ))
.

Definition abacus_entail_wit_2_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH6 : (k < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= k)) (PreH13 : (answer = (AbacusCount (l) (k)))) (PreH14 : ((@NoDup Z) l )) (PreH15 : (AbacusValues l )),
  (0 <= (AbacusCount (l) ((k + 1 ))))
.

Definition abacus_entail_wit_2_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH6 : (k < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= k)) (PreH13 : (answer = (AbacusCount (l) (k)))) (PreH14 : ((@NoDup Z) l )) (PreH15 : (AbacusValues l )),
  ((answer + 1 ) = (AbacusCount (l) ((k + 1 ))))
.

Definition abacus_entail_wit_2_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH6 : (k < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= k)) (PreH13 : (answer = (AbacusCount (l) (k)))) (PreH14 : ((@NoDup Z) l )) (PreH15 : (AbacusValues l )),
  ((answer + 1 ) = (AbacusCount (l) ((k + 1 ))))
.

Definition abacus_entail_wit_2_1_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH6 : (k < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= k)) (PreH13 : (answer = (AbacusCount (l) (k)))) (PreH14 : ((@NoDup Z) l )) (PreH15 : (AbacusValues l )),
  ((answer + 1 ) = (AbacusCount (l) ((k + 1 ))))
.

Definition abacus_entail_wit_2_2 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH5 : (k < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 100)) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= k)) (PreH12 : (answer = (AbacusCount (l) (k)))) (PreH13 : ((@NoDup Z) l )) (PreH14 : (AbacusValues l )),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "answer" ) )) # Int  |-> (answer + 0 ))
|--
  EX (k_2: Z)  (answer_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= n) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= k_2) ”
  &&  “ (answer_2 = (AbacusCount (l) (k_2))) ”
  &&  “ ((@NoDup Z) l ) ”
  &&  “ (AbacusValues l ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (retval = 0)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH6 : (k < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= k)) (PreH13 : (answer = (AbacusCount (l) (k)))) (PreH14 : ((@NoDup Z) l )) (PreH15 : (AbacusValues l )),
  TT && emp 
|--
  “ ((AbacusCount (l) ((k + 1 ))) <= (k + 1 )) ”
  &&  “ (0 <= (AbacusCount (l) ((k + 1 )))) ”
  &&  “ ((answer + 0 ) = (AbacusCount (l) ((k + 1 )))) ”
  &&  “ ((answer + 0 ) = (AbacusCount (l) ((k + 1 )))) ”
  &&  “ ((answer + 0 ) = (AbacusCount (l) ((k + 1 )))) ”
  &&  emp
).

Definition abacus_entail_wit_2_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (retval = 0)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH6 : (k < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= k)) (PreH13 : (answer = (AbacusCount (l) (k)))) (PreH14 : ((@NoDup Z) l )) (PreH15 : (AbacusValues l )),
  ((AbacusCount (l) ((k + 1 ))) <= (k + 1 ))
.

Definition abacus_entail_wit_2_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (retval = 0)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH6 : (k < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= k)) (PreH13 : (answer = (AbacusCount (l) (k)))) (PreH14 : ((@NoDup Z) l )) (PreH15 : (AbacusValues l )),
  (0 <= (AbacusCount (l) ((k + 1 ))))
.

Definition abacus_entail_wit_2_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (retval = 0)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH6 : (k < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= k)) (PreH13 : (answer = (AbacusCount (l) (k)))) (PreH14 : ((@NoDup Z) l )) (PreH15 : (AbacusValues l )),
  ((answer + 0 ) = (AbacusCount (l) ((k + 1 ))))
.

Definition abacus_entail_wit_2_2_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (retval = 0)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH6 : (k < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= k)) (PreH13 : (answer = (AbacusCount (l) (k)))) (PreH14 : ((@NoDup Z) l )) (PreH15 : (AbacusValues l )),
  ((answer + 0 ) = (AbacusCount (l) ((k + 1 ))))
.

Definition abacus_entail_wit_2_2_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (k: Z) (answer: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (retval = 0)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((retval = 1) <-> (HasTwoSum l (Znth k l 0) ))) (PreH6 : (k < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 100)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= k)) (PreH13 : (answer = (AbacusCount (l) (k)))) (PreH14 : ((@NoDup Z) l )) (PreH15 : (AbacusValues l )),
  ((answer + 0 ) = (AbacusCount (l) ((k + 1 ))))
.

Definition abacus_return_wit_1 :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z)  (PreH1 : (k >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (0 <= answer)) (PreH7 : (answer <= k)) (PreH8 : (answer = (AbacusCount (l) (k)))) (PreH9 : ((@NoDup Z) l )) (PreH10 : (AbacusValues l )),
  (IntArray.full a n l )
|--
  “ (answer = (AbacusCount (l) (n))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (k: Z) (answer: Z)  (PreH1 : (k >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (0 <= answer)) (PreH7 : (answer <= k)) (PreH8 : (answer = (AbacusCount (l) (k)))) (PreH9 : ((@NoDup Z) l )) (PreH10 : (AbacusValues l )),
  TT && emp 
|--
  “ (answer = (AbacusCount (l) (n))) ”
  &&  emp
).

Definition abacus_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (k: Z) (answer: Z)  (PreH1 : (k >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (0 <= answer)) (PreH7 : (answer <= k)) (PreH8 : (answer = (AbacusCount (l) (k)))) (PreH9 : ((@NoDup Z) l )) (PreH10 : (AbacusValues l )),
  (answer = (AbacusCount (l) (n)))
.

Definition abacus_partial_solve_wit_1 :=
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z)  (PreH1 : (k < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (0 <= answer)) (PreH7 : (answer <= k)) (PreH8 : (answer = (AbacusCount (l) (k)))) (PreH9 : ((@NoDup Z) l )) (PreH10 : (AbacusValues l )),
  (IntArray.full a n l )
|--
  “ (k < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= k) ”
  &&  “ (answer = (AbacusCount (l) (k))) ”
  &&  “ ((@NoDup Z) l ) ”
  &&  “ (AbacusValues l ) ”
  &&  (((a + (k * sizeof(INT)))) # Int  |-> (Znth k l 0))
  **  (IntArray.missing_i a k 0 n l )
.

Definition abacus_partial_solve_wit_2_pure :=
(
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z)  (PreH1 : (k < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (0 <= answer)) (PreH7 : (answer <= k)) (PreH8 : (answer = (AbacusCount (l) (k)))) (PreH9 : ((@NoDup Z) l )) (PreH10 : (AbacusValues l )),
  (IntArray.full a n l )
  **  ((( &( "found" ) )) # Bool  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((Znth k l 0) <= 10000) ”
  &&  “ (1 <= (Znth k l 0)) ”
) \/
(
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z)  (PreH1 : (answer <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (answer >= INT_MIN)) (PreH5 : (k >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (k < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 100)) (PreH10 : (0 <= k)) (PreH11 : (k <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= k)) (PreH14 : (answer = (AbacusCount (l) (k)))) (PreH15 : ((@NoDup Z) l )) (PreH16 : (AbacusValues l )),
  (IntArray.full a n l )
  **  ((( &( "found" ) )) # Bool  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= (Znth k l 0)) ”
  &&  “ ((Znth k l 0) <= 10000) ”
).

Definition abacus_partial_solve_wit_2_pure_split_goal_1 :=
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z)  (PreH1 : (answer <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (answer >= INT_MIN)) (PreH5 : (k >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (k < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 100)) (PreH10 : (0 <= k)) (PreH11 : (k <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= k)) (PreH14 : (answer = (AbacusCount (l) (k)))) (PreH15 : ((@NoDup Z) l )) (PreH16 : (AbacusValues l )),
  (IntArray.full a n l )
  **  ((( &( "found" ) )) # Bool  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= (Znth k l 0)) ”
.

Definition abacus_partial_solve_wit_2_pure_split_goal_2 :=
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z)  (PreH1 : (answer <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (answer >= INT_MIN)) (PreH5 : (k >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (k < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 100)) (PreH10 : (0 <= k)) (PreH11 : (k <= n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= k)) (PreH14 : (answer = (AbacusCount (l) (k)))) (PreH15 : ((@NoDup Z) l )) (PreH16 : (AbacusValues l )),
  (IntArray.full a n l )
  **  ((( &( "found" ) )) # Bool  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((Znth k l 0) <= 10000) ”
.

Definition abacus_partial_solve_wit_2_aux :=
forall (l: (@list Z)) (a: Z) (n: Z) (k: Z) (answer: Z)  (PreH1 : (k < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (0 <= answer)) (PreH7 : (answer <= k)) (PreH8 : (answer = (AbacusCount (l) (k)))) (PreH9 : ((@NoDup Z) l )) (PreH10 : (AbacusValues l )),
  (IntArray.full a n l )
|--
  “ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= (Znth k l 0)) ”
  &&  “ ((Znth k l 0) <= 10000) ”
  &&  “ (AbacusValues l ) ”
  &&  “ (k < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= k) ”
  &&  “ (answer = (AbacusCount (l) (k))) ”
  &&  “ ((@NoDup Z) l ) ”
  &&  “ (AbacusValues l ) ”
  &&  (IntArray.full a n l )
.

Definition abacus_partial_solve_wit_2 := abacus_partial_solve_wit_2_pure -> abacus_partial_solve_wit_2_aux.

Module Type VC_Correct.


Axiom proof_of_abacus_has_sum_safety_wit_1 : abacus_has_sum_safety_wit_1.
Axiom proof_of_abacus_has_sum_safety_wit_2 : abacus_has_sum_safety_wit_2.
Axiom proof_of_abacus_has_sum_safety_wit_3 : abacus_has_sum_safety_wit_3.
Axiom proof_of_abacus_has_sum_safety_wit_4 : abacus_has_sum_safety_wit_4.
Axiom proof_of_abacus_has_sum_safety_wit_5 : abacus_has_sum_safety_wit_5.
Axiom proof_of_abacus_has_sum_safety_wit_6 : abacus_has_sum_safety_wit_6.
Axiom proof_of_abacus_has_sum_safety_wit_7 : abacus_has_sum_safety_wit_7.
Axiom proof_of_abacus_has_sum_safety_wit_8 : abacus_has_sum_safety_wit_8.
Axiom proof_of_abacus_has_sum_safety_wit_9 : abacus_has_sum_safety_wit_9.
Axiom proof_of_abacus_has_sum_safety_wit_10 : abacus_has_sum_safety_wit_10.
Axiom proof_of_abacus_has_sum_safety_wit_11 : abacus_has_sum_safety_wit_11.
Axiom proof_of_abacus_has_sum_safety_wit_12 : abacus_has_sum_safety_wit_12.
Axiom proof_of_abacus_has_sum_entail_wit_1 : abacus_has_sum_entail_wit_1.
Axiom proof_of_abacus_has_sum_entail_wit_2 : abacus_has_sum_entail_wit_2.
Axiom proof_of_abacus_has_sum_entail_wit_3_1 : abacus_has_sum_entail_wit_3_1.
Axiom proof_of_abacus_has_sum_entail_wit_3_2 : abacus_has_sum_entail_wit_3_2.
Axiom proof_of_abacus_has_sum_entail_wit_4 : abacus_has_sum_entail_wit_4.
Axiom proof_of_abacus_has_sum_return_wit_1 : abacus_has_sum_return_wit_1.
Axiom proof_of_abacus_has_sum_partial_solve_wit_1 : abacus_has_sum_partial_solve_wit_1.
Axiom proof_of_abacus_has_sum_partial_solve_wit_2 : abacus_has_sum_partial_solve_wit_2.
Axiom proof_of_abacus_safety_wit_1 : abacus_safety_wit_1.
Axiom proof_of_abacus_safety_wit_2 : abacus_safety_wit_2.
Axiom proof_of_abacus_safety_wit_3 : abacus_safety_wit_3.
Axiom proof_of_abacus_safety_wit_4 : abacus_safety_wit_4.
Axiom proof_of_abacus_safety_wit_5 : abacus_safety_wit_5.
Axiom proof_of_abacus_safety_wit_6 : abacus_safety_wit_6.
Axiom proof_of_abacus_safety_wit_7 : abacus_safety_wit_7.
Axiom proof_of_abacus_safety_wit_8 : abacus_safety_wit_8.
Axiom proof_of_abacus_entail_wit_1 : abacus_entail_wit_1.
Axiom proof_of_abacus_entail_wit_2_1 : abacus_entail_wit_2_1.
Axiom proof_of_abacus_entail_wit_2_2 : abacus_entail_wit_2_2.
Axiom proof_of_abacus_return_wit_1 : abacus_return_wit_1.
Axiom proof_of_abacus_partial_solve_wit_1 : abacus_partial_solve_wit_1.
Axiom proof_of_abacus_partial_solve_wit_2_pure : abacus_partial_solve_wit_2_pure.
Axiom proof_of_abacus_partial_solve_wit_2 : abacus_partial_solve_wit_2.

End VC_Correct.
