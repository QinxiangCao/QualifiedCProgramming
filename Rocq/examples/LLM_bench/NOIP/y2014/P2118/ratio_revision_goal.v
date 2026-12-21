From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2118 Require Import ratio_revision_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2118 Require Import ratio_revision_c_program_spec.
Import ratio_revision_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2118.ratio_revision_lib.
Local Open Scope sac_scope.

(*----- Function gcd -----*)

Definition gcd_safety_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (y >= INT_MIN)) (PreH4 : (INT_MIN < x)) (PreH5 : (INT_MIN < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gcd_safety_wit_2 :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (x <= INT_MAX)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (INT_MIN < x)) (PreH6 : (INT_MIN < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((x <> (INT_MIN)) \/ (y <> (-1))) ”
  &&  “ (y <> 0) ”
.

Definition gcd_entail_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (INT_MIN < x)) (PreH2 : (INT_MIN < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (x <= INT_MAX) ”
  &&  “ (y <= INT_MAX) ”
  &&  “ (y >= INT_MIN) ”
  &&  “ (INT_MIN < x) ”
  &&  “ (INT_MIN < y) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
.

Definition gcd_return_wit_1 :=
(
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zgcd (y) ((x % ( y ) ))))) (PreH2 : (y <> 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  TT && emp 
|--
  “ (retval = (Zgcd (x) (y))) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zgcd (y) ((x % ( y ) ))))) (PreH2 : (y <> 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  TT && emp 
|--
  “ (retval = (Zgcd (x) (y))) ”
  &&  emp
).

Definition gcd_return_wit_1_split_goal_1 :=
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zgcd (y) ((x % ( y ) ))))) (PreH2 : (y <> 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  (retval = (Zgcd (x) (y)))
.

Definition gcd_return_wit_2 :=
(
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zabs (x)))) (PreH2 : (y = 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  TT && emp 
|--
  “ (retval = (Zgcd (x) (y))) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zabs (x)))) (PreH2 : (y = 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  TT && emp 
|--
  “ (retval = (Zgcd (x) (0))) ”
  &&  emp
).

Definition gcd_return_wit_2_split_goal_1 :=
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zabs (x)))) (PreH2 : (y = 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  (retval = (Zgcd (x) (0)))
.

Definition gcd_partial_solve_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (x <= INT_MAX)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (INT_MIN < x)) (PreH6 : (INT_MIN < y)),
  TT && emp 
|--
  “ (INT_MIN < x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (y = 0) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (y <= INT_MAX) ”
  &&  “ (y >= INT_MIN) ”
  &&  “ (INT_MIN < x) ”
  &&  “ (INT_MIN < y) ”
  &&  emp
.

Definition gcd_partial_solve_wit_2_pure :=
(
forall (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (x <= INT_MAX)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (INT_MIN < x)) (PreH6 : (INT_MIN < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (INT_MIN < (x % ( y ) )) ”
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (x >= INT_MIN)) (PreH2 : (y <> 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (INT_MIN < (x % ( y ) )) ”
).

Definition gcd_partial_solve_wit_2_pure_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x >= INT_MIN)) (PreH2 : (y <> 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (INT_MIN < (x % ( y ) )) ”
.

Definition gcd_partial_solve_wit_2_aux :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (x <= INT_MAX)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (INT_MIN < x)) (PreH6 : (INT_MIN < y)),
  TT && emp 
|--
  “ (INT_MIN < y) ”
  &&  “ (INT_MIN < (x % ( y ) )) ”
  &&  “ (y <> 0) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (y <= INT_MAX) ”
  &&  “ (y >= INT_MIN) ”
  &&  “ (INT_MIN < x) ”
  &&  “ (INT_MIN < y) ”
  &&  emp
.

Definition gcd_partial_solve_wit_2 := gcd_partial_solve_wit_2_pure -> gcd_partial_solve_wit_2_aux.

(*----- Function abs -----*)

Definition abs_safety_wit_1 :=
forall (x: Z)  (PreH1 : (INT_MIN < x)) (PreH2 : (x <= INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition abs_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (x <> (INT_MIN)) ”
.

Definition abs_return_wit_1 :=
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ (x = (Zabs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ (x = (Zabs (x))) ”
  &&  emp
).

Definition abs_return_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  (x = (Zabs (x)))
.

Definition abs_return_wit_2 :=
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((-x) = (Zabs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((-x) = (Zabs (x))) ”
  &&  emp
).

Definition abs_return_wit_2_split_goal_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  ((-x) = (Zabs (x)))
.

(*----- Function ratio -----*)

Definition ratio_safety_wit_1 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= L)) (PreH6 : (L <= 100)) (PreH7 : (A <= (L * B ))),
  ((( &( "best_den" ) )) # Int  |->_)
  **  ((( &( "best_num" ) )) # Int  |-> L)
  **  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ratio_safety_wit_2 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= L)) (PreH6 : (L <= 100)) (PreH7 : (A <= (L * B ))),
  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "best_den" ) )) # Int  |-> 1)
  **  ((( &( "best_num" ) )) # Int  |-> L)
  **  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ratio_safety_wit_3 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (best_num: Z) (best_den: Z)  (PreH1 : (p <= L)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= L)) (PreH7 : (L <= 100)) (PreH8 : (A <= (L * B ))) (PreH9 : (1 <= p)) (PreH10 : (p <= (L + 1 ))) (PreH11 : (1 <= best_num)) (PreH12 : (best_num <= L)) (PreH13 : (1 <= best_den)) (PreH14 : (best_den <= L)) (PreH15 : (RatioPrefixOptimal A B L p 1 best_num best_den )),
  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "best_num" ) )) # Int  |-> best_num)
  **  ((( &( "best_den" ) )) # Int  |-> best_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ratio_safety_wit_4 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z)  (PreH1 : (q <= L)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= L)) (PreH7 : (L <= 100)) (PreH8 : (A <= (L * B ))) (PreH9 : (1 <= p)) (PreH10 : (p <= L)) (PreH11 : (1 <= q)) (PreH12 : (q <= (L + 1 ))) (PreH13 : (1 <= best_num)) (PreH14 : (best_num <= L)) (PreH15 : (1 <= best_den)) (PreH16 : (best_den <= L)) (PreH17 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> best_num)
  **  ((( &( "best_den" ) )) # Int  |-> best_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ ((A * q ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (A * q )) ”
.

Definition ratio_safety_wit_5 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z)  (PreH1 : (q <= L)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= L)) (PreH7 : (L <= 100)) (PreH8 : (A <= (L * B ))) (PreH9 : (1 <= p)) (PreH10 : (p <= L)) (PreH11 : (1 <= q)) (PreH12 : (q <= (L + 1 ))) (PreH13 : (1 <= best_num)) (PreH14 : (best_num <= L)) (PreH15 : (1 <= best_den)) (PreH16 : (best_den <= L)) (PreH17 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> best_num)
  **  ((( &( "best_den" ) )) # Int  |-> best_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ ((p * B ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p * B )) ”
.

Definition ratio_safety_wit_6 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : (retval = (Zgcd (p) (q)))) (PreH2 : ((p * B ) >= (A * q ))) (PreH3 : (q <= L)) (PreH4 : (1 <= A)) (PreH5 : (A <= 1000000)) (PreH6 : (1 <= B)) (PreH7 : (B <= 1000000)) (PreH8 : (1 <= L)) (PreH9 : (L <= 100)) (PreH10 : (A <= (L * B ))) (PreH11 : (1 <= p)) (PreH12 : (p <= L)) (PreH13 : (1 <= q)) (PreH14 : (q <= (L + 1 ))) (PreH15 : (1 <= best_num)) (PreH16 : (best_num <= L)) (PreH17 : (1 <= best_den)) (PreH18 : (best_den <= L)) (PreH19 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> best_num)
  **  ((( &( "best_den" ) )) # Int  |-> best_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ratio_safety_wit_7 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = (Zgcd (p) (q)))) (PreH3 : ((p * B ) >= (A * q ))) (PreH4 : (q <= L)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= L)) (PreH10 : (L <= 100)) (PreH11 : (A <= (L * B ))) (PreH12 : (1 <= p)) (PreH13 : (p <= L)) (PreH14 : (1 <= q)) (PreH15 : (q <= (L + 1 ))) (PreH16 : (1 <= best_num)) (PreH17 : (best_num <= L)) (PreH18 : (1 <= best_den)) (PreH19 : (best_den <= L)) (PreH20 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> best_num)
  **  ((( &( "best_den" ) )) # Int  |-> best_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ ((best_num * q ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (best_num * q )) ”
.

Definition ratio_safety_wit_8 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = (Zgcd (p) (q)))) (PreH3 : ((p * B ) >= (A * q ))) (PreH4 : (q <= L)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= L)) (PreH10 : (L <= 100)) (PreH11 : (A <= (L * B ))) (PreH12 : (1 <= p)) (PreH13 : (p <= L)) (PreH14 : (1 <= q)) (PreH15 : (q <= (L + 1 ))) (PreH16 : (1 <= best_num)) (PreH17 : (best_num <= L)) (PreH18 : (1 <= best_den)) (PreH19 : (best_den <= L)) (PreH20 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> best_num)
  **  ((( &( "best_den" ) )) # Int  |-> best_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ ((p * best_den ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p * best_den )) ”
.

Definition ratio_safety_wit_9 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : ((p * best_den ) < (best_num * q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (Zgcd (p) (q)))) (PreH4 : ((p * B ) >= (A * q ))) (PreH5 : (q <= L)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= L)) (PreH11 : (L <= 100)) (PreH12 : (A <= (L * B ))) (PreH13 : (1 <= p)) (PreH14 : (p <= L)) (PreH15 : (1 <= q)) (PreH16 : (q <= (L + 1 ))) (PreH17 : (1 <= best_num)) (PreH18 : (best_num <= L)) (PreH19 : (1 <= best_den)) (PreH20 : (best_den <= L)) (PreH21 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> p)
  **  ((( &( "best_den" ) )) # Int  |-> q)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition ratio_safety_wit_10 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : ((p * best_den ) < (best_num * q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (Zgcd (p) (q)))) (PreH4 : ((p * B ) >= (A * q ))) (PreH5 : (q <= L)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= L)) (PreH11 : (L <= 100)) (PreH12 : (A <= (L * B ))) (PreH13 : (1 <= p)) (PreH14 : (p <= L)) (PreH15 : (1 <= q)) (PreH16 : (q <= (L + 1 ))) (PreH17 : (1 <= best_num)) (PreH18 : (best_num <= L)) (PreH19 : (1 <= best_den)) (PreH20 : (best_den <= L)) (PreH21 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> p)
  **  ((( &( "best_den" ) )) # Int  |-> q)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ratio_safety_wit_11 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : ((p * best_den ) >= (best_num * q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (Zgcd (p) (q)))) (PreH4 : ((p * B ) >= (A * q ))) (PreH5 : (q <= L)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= L)) (PreH11 : (L <= 100)) (PreH12 : (A <= (L * B ))) (PreH13 : (1 <= p)) (PreH14 : (p <= L)) (PreH15 : (1 <= q)) (PreH16 : (q <= (L + 1 ))) (PreH17 : (1 <= best_num)) (PreH18 : (best_num <= L)) (PreH19 : (1 <= best_den)) (PreH20 : (best_den <= L)) (PreH21 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> best_num)
  **  ((( &( "best_den" ) )) # Int  |-> best_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition ratio_safety_wit_12 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : ((p * best_den ) >= (best_num * q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (Zgcd (p) (q)))) (PreH4 : ((p * B ) >= (A * q ))) (PreH5 : (q <= L)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= L)) (PreH11 : (L <= 100)) (PreH12 : (A <= (L * B ))) (PreH13 : (1 <= p)) (PreH14 : (p <= L)) (PreH15 : (1 <= q)) (PreH16 : (q <= (L + 1 ))) (PreH17 : (1 <= best_num)) (PreH18 : (best_num <= L)) (PreH19 : (1 <= best_den)) (PreH20 : (best_den <= L)) (PreH21 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> best_num)
  **  ((( &( "best_den" ) )) # Int  |-> best_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ratio_safety_wit_13 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = (Zgcd (p) (q)))) (PreH3 : ((p * B ) >= (A * q ))) (PreH4 : (q <= L)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= L)) (PreH10 : (L <= 100)) (PreH11 : (A <= (L * B ))) (PreH12 : (1 <= p)) (PreH13 : (p <= L)) (PreH14 : (1 <= q)) (PreH15 : (q <= (L + 1 ))) (PreH16 : (1 <= best_num)) (PreH17 : (best_num <= L)) (PreH18 : (1 <= best_den)) (PreH19 : (best_den <= L)) (PreH20 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> best_num)
  **  ((( &( "best_den" ) )) # Int  |-> best_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition ratio_safety_wit_14 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = (Zgcd (p) (q)))) (PreH3 : ((p * B ) >= (A * q ))) (PreH4 : (q <= L)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= L)) (PreH10 : (L <= 100)) (PreH11 : (A <= (L * B ))) (PreH12 : (1 <= p)) (PreH13 : (p <= L)) (PreH14 : (1 <= q)) (PreH15 : (q <= (L + 1 ))) (PreH16 : (1 <= best_num)) (PreH17 : (best_num <= L)) (PreH18 : (1 <= best_den)) (PreH19 : (best_den <= L)) (PreH20 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> best_num)
  **  ((( &( "best_den" ) )) # Int  |-> best_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ratio_safety_wit_15 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z)  (PreH1 : ((p * B ) < (A * q ))) (PreH2 : (q <= L)) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= L)) (PreH8 : (L <= 100)) (PreH9 : (A <= (L * B ))) (PreH10 : (1 <= p)) (PreH11 : (p <= L)) (PreH12 : (1 <= q)) (PreH13 : (q <= (L + 1 ))) (PreH14 : (1 <= best_num)) (PreH15 : (best_num <= L)) (PreH16 : (1 <= best_den)) (PreH17 : (best_den <= L)) (PreH18 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> best_num)
  **  ((( &( "best_den" ) )) # Int  |-> best_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition ratio_safety_wit_16 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z)  (PreH1 : ((p * B ) < (A * q ))) (PreH2 : (q <= L)) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= L)) (PreH8 : (L <= 100)) (PreH9 : (A <= (L * B ))) (PreH10 : (1 <= p)) (PreH11 : (p <= L)) (PreH12 : (1 <= q)) (PreH13 : (q <= (L + 1 ))) (PreH14 : (1 <= best_num)) (PreH15 : (best_num <= L)) (PreH16 : (1 <= best_den)) (PreH17 : (best_den <= L)) (PreH18 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> best_num)
  **  ((( &( "best_den" ) )) # Int  |-> best_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ratio_safety_wit_17 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z)  (PreH1 : (q > L)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= L)) (PreH7 : (L <= 100)) (PreH8 : (A <= (L * B ))) (PreH9 : (1 <= p)) (PreH10 : (p <= L)) (PreH11 : (1 <= q)) (PreH12 : (q <= (L + 1 ))) (PreH13 : (1 <= best_num)) (PreH14 : (best_num <= L)) (PreH15 : (1 <= best_den)) (PreH16 : (best_den <= L)) (PreH17 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> best_num)
  **  ((( &( "best_den" ) )) # Int  |-> best_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition ratio_safety_wit_18 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z)  (PreH1 : (q > L)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= L)) (PreH7 : (L <= 100)) (PreH8 : (A <= (L * B ))) (PreH9 : (1 <= p)) (PreH10 : (p <= L)) (PreH11 : (1 <= q)) (PreH12 : (q <= (L + 1 ))) (PreH13 : (1 <= best_num)) (PreH14 : (best_num <= L)) (PreH15 : (1 <= best_den)) (PreH16 : (best_den <= L)) (PreH17 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((( &( "A" ) )) # Int  |-> A)
  **  ((( &( "B" ) )) # Int  |-> B)
  **  ((( &( "L" ) )) # Int  |-> L)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "best_num" ) )) # Int  |-> best_num)
  **  ((( &( "best_den" ) )) # Int  |-> best_den)
  **  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ratio_entail_wit_1 :=
(
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= L)) (PreH6 : (L <= 100)) (PreH7 : (A <= (L * B ))),
  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= 100) ”
  &&  “ (A <= (L * B )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (L + 1 )) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= L) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= L) ”
  &&  “ (RatioPrefixOptimal A B L 1 1 L 1 ) ”
  &&  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
) \/
(
forall (A: Z) (B: Z) (L: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= L)) (PreH6 : (L <= 100)) (PreH7 : (A <= (L * B ))),
  TT && emp 
|--
  “ (RatioPrefixOptimal A B L 1 1 L 1 ) ”
  &&  emp
).

Definition ratio_entail_wit_1_split_goal_1 :=
forall (A: Z) (B: Z) (L: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= 1000000)) (PreH3 : (1 <= B)) (PreH4 : (B <= 1000000)) (PreH5 : (1 <= L)) (PreH6 : (L <= 100)) (PreH7 : (A <= (L * B ))),
  (RatioPrefixOptimal A B L 1 1 L 1 )
.

Definition ratio_entail_wit_2 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (best_num: Z) (best_den: Z)  (PreH1 : (p <= L)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= L)) (PreH7 : (L <= 100)) (PreH8 : (A <= (L * B ))) (PreH9 : (1 <= p)) (PreH10 : (p <= (L + 1 ))) (PreH11 : (1 <= best_num)) (PreH12 : (best_num <= L)) (PreH13 : (1 <= best_den)) (PreH14 : (best_den <= L)) (PreH15 : (RatioPrefixOptimal A B L p 1 best_num best_den )),
  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= 100) ”
  &&  “ (A <= (L * B )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= L) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (L + 1 )) ”
  &&  “ (1 <= best_num) ”
  &&  “ (best_num <= L) ”
  &&  “ (1 <= best_den) ”
  &&  “ (best_den <= L) ”
  &&  “ (RatioPrefixOptimal A B L p 1 best_num best_den ) ”
  &&  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
.

Definition ratio_entail_wit_3_1 :=
(
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : ((p * best_den ) < (best_num * q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (Zgcd (p) (q)))) (PreH4 : ((p * B ) >= (A * q ))) (PreH5 : (q <= L)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= L)) (PreH11 : (L <= 100)) (PreH12 : (A <= (L * B ))) (PreH13 : (1 <= p)) (PreH14 : (p <= L)) (PreH15 : (1 <= q)) (PreH16 : (q <= (L + 1 ))) (PreH17 : (1 <= best_num)) (PreH18 : (best_num <= L)) (PreH19 : (1 <= best_den)) (PreH20 : (best_den <= L)) (PreH21 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= 100) ”
  &&  “ (A <= (L * B )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= L) ”
  &&  “ (1 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (L + 1 )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= L) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= L) ”
  &&  “ (RatioPrefixOptimal A B L p (q + 1 ) p q ) ”
  &&  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
) \/
(
forall (A: Z) (B: Z) (L: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : ((p * best_den ) < (best_num * q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (Zgcd (p) (q)))) (PreH4 : ((p * B ) >= (A * q ))) (PreH5 : (q <= L)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= L)) (PreH11 : (L <= 100)) (PreH12 : (A <= (L * B ))) (PreH13 : (1 <= p)) (PreH14 : (p <= L)) (PreH15 : (1 <= q)) (PreH16 : (q <= (L + 1 ))) (PreH17 : (1 <= best_num)) (PreH18 : (best_num <= L)) (PreH19 : (1 <= best_den)) (PreH20 : (best_den <= L)) (PreH21 : (RatioPrefixOptimal A B L p q best_num best_den )),
  TT && emp 
|--
  “ (RatioPrefixOptimal A B L p (q + 1 ) p q ) ”
  &&  emp
).

Definition ratio_entail_wit_3_1_split_goal_1 :=
forall (A: Z) (B: Z) (L: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : ((p * best_den ) < (best_num * q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (Zgcd (p) (q)))) (PreH4 : ((p * B ) >= (A * q ))) (PreH5 : (q <= L)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= L)) (PreH11 : (L <= 100)) (PreH12 : (A <= (L * B ))) (PreH13 : (1 <= p)) (PreH14 : (p <= L)) (PreH15 : (1 <= q)) (PreH16 : (q <= (L + 1 ))) (PreH17 : (1 <= best_num)) (PreH18 : (best_num <= L)) (PreH19 : (1 <= best_den)) (PreH20 : (best_den <= L)) (PreH21 : (RatioPrefixOptimal A B L p q best_num best_den )),
  (RatioPrefixOptimal A B L p (q + 1 ) p q )
.

Definition ratio_entail_wit_3_2 :=
(
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : ((p * best_den ) >= (best_num * q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (Zgcd (p) (q)))) (PreH4 : ((p * B ) >= (A * q ))) (PreH5 : (q <= L)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= L)) (PreH11 : (L <= 100)) (PreH12 : (A <= (L * B ))) (PreH13 : (1 <= p)) (PreH14 : (p <= L)) (PreH15 : (1 <= q)) (PreH16 : (q <= (L + 1 ))) (PreH17 : (1 <= best_num)) (PreH18 : (best_num <= L)) (PreH19 : (1 <= best_den)) (PreH20 : (best_den <= L)) (PreH21 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= 100) ”
  &&  “ (A <= (L * B )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= L) ”
  &&  “ (1 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (L + 1 )) ”
  &&  “ (1 <= best_num) ”
  &&  “ (best_num <= L) ”
  &&  “ (1 <= best_den) ”
  &&  “ (best_den <= L) ”
  &&  “ (RatioPrefixOptimal A B L p (q + 1 ) best_num best_den ) ”
  &&  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
) \/
(
forall (A: Z) (B: Z) (L: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : ((p * best_den ) >= (best_num * q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (Zgcd (p) (q)))) (PreH4 : ((p * B ) >= (A * q ))) (PreH5 : (q <= L)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= L)) (PreH11 : (L <= 100)) (PreH12 : (A <= (L * B ))) (PreH13 : (1 <= p)) (PreH14 : (p <= L)) (PreH15 : (1 <= q)) (PreH16 : (q <= (L + 1 ))) (PreH17 : (1 <= best_num)) (PreH18 : (best_num <= L)) (PreH19 : (1 <= best_den)) (PreH20 : (best_den <= L)) (PreH21 : (RatioPrefixOptimal A B L p q best_num best_den )),
  TT && emp 
|--
  “ (RatioPrefixOptimal A B L p (q + 1 ) best_num best_den ) ”
  &&  emp
).

Definition ratio_entail_wit_3_2_split_goal_1 :=
forall (A: Z) (B: Z) (L: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : ((p * best_den ) >= (best_num * q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (Zgcd (p) (q)))) (PreH4 : ((p * B ) >= (A * q ))) (PreH5 : (q <= L)) (PreH6 : (1 <= A)) (PreH7 : (A <= 1000000)) (PreH8 : (1 <= B)) (PreH9 : (B <= 1000000)) (PreH10 : (1 <= L)) (PreH11 : (L <= 100)) (PreH12 : (A <= (L * B ))) (PreH13 : (1 <= p)) (PreH14 : (p <= L)) (PreH15 : (1 <= q)) (PreH16 : (q <= (L + 1 ))) (PreH17 : (1 <= best_num)) (PreH18 : (best_num <= L)) (PreH19 : (1 <= best_den)) (PreH20 : (best_den <= L)) (PreH21 : (RatioPrefixOptimal A B L p q best_num best_den )),
  (RatioPrefixOptimal A B L p (q + 1 ) best_num best_den )
.

Definition ratio_entail_wit_3_3 :=
(
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = (Zgcd (p) (q)))) (PreH3 : ((p * B ) >= (A * q ))) (PreH4 : (q <= L)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= L)) (PreH10 : (L <= 100)) (PreH11 : (A <= (L * B ))) (PreH12 : (1 <= p)) (PreH13 : (p <= L)) (PreH14 : (1 <= q)) (PreH15 : (q <= (L + 1 ))) (PreH16 : (1 <= best_num)) (PreH17 : (best_num <= L)) (PreH18 : (1 <= best_den)) (PreH19 : (best_den <= L)) (PreH20 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= 100) ”
  &&  “ (A <= (L * B )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= L) ”
  &&  “ (1 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (L + 1 )) ”
  &&  “ (1 <= best_num) ”
  &&  “ (best_num <= L) ”
  &&  “ (1 <= best_den) ”
  &&  “ (best_den <= L) ”
  &&  “ (RatioPrefixOptimal A B L p (q + 1 ) best_num best_den ) ”
  &&  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
) \/
(
forall (A: Z) (B: Z) (L: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = (Zgcd (p) (q)))) (PreH3 : ((p * B ) >= (A * q ))) (PreH4 : (q <= L)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= L)) (PreH10 : (L <= 100)) (PreH11 : (A <= (L * B ))) (PreH12 : (1 <= p)) (PreH13 : (p <= L)) (PreH14 : (1 <= q)) (PreH15 : (q <= (L + 1 ))) (PreH16 : (1 <= best_num)) (PreH17 : (best_num <= L)) (PreH18 : (1 <= best_den)) (PreH19 : (best_den <= L)) (PreH20 : (RatioPrefixOptimal A B L p q best_num best_den )),
  TT && emp 
|--
  “ (RatioPrefixOptimal A B L p (q + 1 ) best_num best_den ) ”
  &&  emp
).

Definition ratio_entail_wit_3_3_split_goal_1 :=
forall (A: Z) (B: Z) (L: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = (Zgcd (p) (q)))) (PreH3 : ((p * B ) >= (A * q ))) (PreH4 : (q <= L)) (PreH5 : (1 <= A)) (PreH6 : (A <= 1000000)) (PreH7 : (1 <= B)) (PreH8 : (B <= 1000000)) (PreH9 : (1 <= L)) (PreH10 : (L <= 100)) (PreH11 : (A <= (L * B ))) (PreH12 : (1 <= p)) (PreH13 : (p <= L)) (PreH14 : (1 <= q)) (PreH15 : (q <= (L + 1 ))) (PreH16 : (1 <= best_num)) (PreH17 : (best_num <= L)) (PreH18 : (1 <= best_den)) (PreH19 : (best_den <= L)) (PreH20 : (RatioPrefixOptimal A B L p q best_num best_den )),
  (RatioPrefixOptimal A B L p (q + 1 ) best_num best_den )
.

Definition ratio_entail_wit_3_4 :=
(
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z)  (PreH1 : ((p * B ) < (A * q ))) (PreH2 : (q <= L)) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= L)) (PreH8 : (L <= 100)) (PreH9 : (A <= (L * B ))) (PreH10 : (1 <= p)) (PreH11 : (p <= L)) (PreH12 : (1 <= q)) (PreH13 : (q <= (L + 1 ))) (PreH14 : (1 <= best_num)) (PreH15 : (best_num <= L)) (PreH16 : (1 <= best_den)) (PreH17 : (best_den <= L)) (PreH18 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= 100) ”
  &&  “ (A <= (L * B )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= L) ”
  &&  “ (1 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (L + 1 )) ”
  &&  “ (1 <= best_num) ”
  &&  “ (best_num <= L) ”
  &&  “ (1 <= best_den) ”
  &&  “ (best_den <= L) ”
  &&  “ (RatioPrefixOptimal A B L p (q + 1 ) best_num best_den ) ”
  &&  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
) \/
(
forall (A: Z) (B: Z) (L: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z)  (PreH1 : ((p * B ) < (A * q ))) (PreH2 : (q <= L)) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= L)) (PreH8 : (L <= 100)) (PreH9 : (A <= (L * B ))) (PreH10 : (1 <= p)) (PreH11 : (p <= L)) (PreH12 : (1 <= q)) (PreH13 : (q <= (L + 1 ))) (PreH14 : (1 <= best_num)) (PreH15 : (best_num <= L)) (PreH16 : (1 <= best_den)) (PreH17 : (best_den <= L)) (PreH18 : (RatioPrefixOptimal A B L p q best_num best_den )),
  TT && emp 
|--
  “ (RatioPrefixOptimal A B L p (q + 1 ) best_num best_den ) ”
  &&  emp
).

Definition ratio_entail_wit_3_4_split_goal_1 :=
forall (A: Z) (B: Z) (L: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z)  (PreH1 : ((p * B ) < (A * q ))) (PreH2 : (q <= L)) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= L)) (PreH8 : (L <= 100)) (PreH9 : (A <= (L * B ))) (PreH10 : (1 <= p)) (PreH11 : (p <= L)) (PreH12 : (1 <= q)) (PreH13 : (q <= (L + 1 ))) (PreH14 : (1 <= best_num)) (PreH15 : (best_num <= L)) (PreH16 : (1 <= best_den)) (PreH17 : (best_den <= L)) (PreH18 : (RatioPrefixOptimal A B L p q best_num best_den )),
  (RatioPrefixOptimal A B L p (q + 1 ) best_num best_den )
.

Definition ratio_entail_wit_4 :=
(
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z)  (PreH1 : (q > L)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= L)) (PreH7 : (L <= 100)) (PreH8 : (A <= (L * B ))) (PreH9 : (1 <= p)) (PreH10 : (p <= L)) (PreH11 : (1 <= q)) (PreH12 : (q <= (L + 1 ))) (PreH13 : (1 <= best_num)) (PreH14 : (best_num <= L)) (PreH15 : (1 <= best_den)) (PreH16 : (best_den <= L)) (PreH17 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= 100) ”
  &&  “ (A <= (L * B )) ”
  &&  “ (1 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= (L + 1 )) ”
  &&  “ (1 <= best_num) ”
  &&  “ (best_num <= L) ”
  &&  “ (1 <= best_den) ”
  &&  “ (best_den <= L) ”
  &&  “ (RatioPrefixOptimal A B L (p + 1 ) 1 best_num best_den ) ”
  &&  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
) \/
(
forall (A: Z) (B: Z) (L: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z)  (PreH1 : (q > L)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= L)) (PreH7 : (L <= 100)) (PreH8 : (A <= (L * B ))) (PreH9 : (1 <= p)) (PreH10 : (p <= L)) (PreH11 : (1 <= q)) (PreH12 : (q <= (L + 1 ))) (PreH13 : (1 <= best_num)) (PreH14 : (best_num <= L)) (PreH15 : (1 <= best_den)) (PreH16 : (best_den <= L)) (PreH17 : (RatioPrefixOptimal A B L p q best_num best_den )),
  TT && emp 
|--
  “ (RatioPrefixOptimal A B L (p + 1 ) 1 best_num best_den ) ”
  &&  emp
).

Definition ratio_entail_wit_4_split_goal_1 :=
forall (A: Z) (B: Z) (L: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z)  (PreH1 : (q > L)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= L)) (PreH7 : (L <= 100)) (PreH8 : (A <= (L * B ))) (PreH9 : (1 <= p)) (PreH10 : (p <= L)) (PreH11 : (1 <= q)) (PreH12 : (q <= (L + 1 ))) (PreH13 : (1 <= best_num)) (PreH14 : (best_num <= L)) (PreH15 : (1 <= best_den)) (PreH16 : (best_den <= L)) (PreH17 : (RatioPrefixOptimal A B L p q best_num best_den )),
  (RatioPrefixOptimal A B L (p + 1 ) 1 best_num best_den )
.

Definition ratio_return_wit_1 :=
(
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (best_num: Z) (best_den: Z)  (PreH1 : (p > L)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= L)) (PreH7 : (L <= 100)) (PreH8 : (A <= (L * B ))) (PreH9 : (1 <= p)) (PreH10 : (p <= (L + 1 ))) (PreH11 : (1 <= best_num)) (PreH12 : (best_num <= L)) (PreH13 : (1 <= best_den)) (PreH14 : (best_den <= L)) (PreH15 : (RatioPrefixOptimal A B L p 1 best_num best_den )),
  ((out_num) # Int  |-> best_num)
  **  ((out_den) # Int  |-> best_den)
|--
  EX (u: Z)  (v: Z) ,
  “ (RatioSpec A B L u v ) ”
  &&  ((out_num) # Int  |-> u)
  **  ((out_den) # Int  |-> v)
) \/
(
forall (A: Z) (B: Z) (L: Z) (p: Z) (best_num: Z) (best_den: Z)  (PreH1 : (p > L)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= L)) (PreH7 : (L <= 100)) (PreH8 : (A <= (L * B ))) (PreH9 : (1 <= p)) (PreH10 : (p <= (L + 1 ))) (PreH11 : (1 <= best_num)) (PreH12 : (best_num <= L)) (PreH13 : (1 <= best_den)) (PreH14 : (best_den <= L)) (PreH15 : (RatioPrefixOptimal A B L p 1 best_num best_den )),
  TT && emp 
|--
  “ (RatioSpec A B L best_num best_den ) ”
  &&  emp
).

Definition ratio_return_wit_1_split_goal_1 :=
forall (A: Z) (B: Z) (L: Z) (p: Z) (best_num: Z) (best_den: Z)  (PreH1 : (p > L)) (PreH2 : (1 <= A)) (PreH3 : (A <= 1000000)) (PreH4 : (1 <= B)) (PreH5 : (B <= 1000000)) (PreH6 : (1 <= L)) (PreH7 : (L <= 100)) (PreH8 : (A <= (L * B ))) (PreH9 : (1 <= p)) (PreH10 : (p <= (L + 1 ))) (PreH11 : (1 <= best_num)) (PreH12 : (best_num <= L)) (PreH13 : (1 <= best_den)) (PreH14 : (best_den <= L)) (PreH15 : (RatioPrefixOptimal A B L p 1 best_num best_den )),
  (RatioSpec A B L best_num best_den )
.

Definition ratio_partial_solve_wit_1 :=
forall (A: Z) (B: Z) (L: Z) (out_num: Z) (out_den: Z) (p: Z) (q: Z) (best_num: Z) (best_den: Z)  (PreH1 : ((p * B ) >= (A * q ))) (PreH2 : (q <= L)) (PreH3 : (1 <= A)) (PreH4 : (A <= 1000000)) (PreH5 : (1 <= B)) (PreH6 : (B <= 1000000)) (PreH7 : (1 <= L)) (PreH8 : (L <= 100)) (PreH9 : (A <= (L * B ))) (PreH10 : (1 <= p)) (PreH11 : (p <= L)) (PreH12 : (1 <= q)) (PreH13 : (q <= (L + 1 ))) (PreH14 : (1 <= best_num)) (PreH15 : (best_num <= L)) (PreH16 : (1 <= best_den)) (PreH17 : (best_den <= L)) (PreH18 : (RatioPrefixOptimal A B L p q best_num best_den )),
  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
|--
  “ (INT_MIN < p) ”
  &&  “ (INT_MIN < q) ”
  &&  “ ((p * B ) >= (A * q )) ”
  &&  “ (q <= L) ”
  &&  “ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= 100) ”
  &&  “ (A <= (L * B )) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= L) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= (L + 1 )) ”
  &&  “ (1 <= best_num) ”
  &&  “ (best_num <= L) ”
  &&  “ (1 <= best_den) ”
  &&  “ (best_den <= L) ”
  &&  “ (RatioPrefixOptimal A B L p q best_num best_den ) ”
  &&  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)
.

Module Type VC_Correct.


Axiom proof_of_gcd_safety_wit_1 : gcd_safety_wit_1.
Axiom proof_of_gcd_safety_wit_2 : gcd_safety_wit_2.
Axiom proof_of_gcd_entail_wit_1 : gcd_entail_wit_1.
Axiom proof_of_gcd_return_wit_1 : gcd_return_wit_1.
Axiom proof_of_gcd_return_wit_2 : gcd_return_wit_2.
Axiom proof_of_gcd_partial_solve_wit_1 : gcd_partial_solve_wit_1.
Axiom proof_of_gcd_partial_solve_wit_2_pure : gcd_partial_solve_wit_2_pure.
Axiom proof_of_gcd_partial_solve_wit_2 : gcd_partial_solve_wit_2.
Axiom proof_of_abs_safety_wit_1 : abs_safety_wit_1.
Axiom proof_of_abs_safety_wit_2 : abs_safety_wit_2.
Axiom proof_of_abs_return_wit_1 : abs_return_wit_1.
Axiom proof_of_abs_return_wit_2 : abs_return_wit_2.
Axiom proof_of_ratio_safety_wit_1 : ratio_safety_wit_1.
Axiom proof_of_ratio_safety_wit_2 : ratio_safety_wit_2.
Axiom proof_of_ratio_safety_wit_3 : ratio_safety_wit_3.
Axiom proof_of_ratio_safety_wit_4 : ratio_safety_wit_4.
Axiom proof_of_ratio_safety_wit_5 : ratio_safety_wit_5.
Axiom proof_of_ratio_safety_wit_6 : ratio_safety_wit_6.
Axiom proof_of_ratio_safety_wit_7 : ratio_safety_wit_7.
Axiom proof_of_ratio_safety_wit_8 : ratio_safety_wit_8.
Axiom proof_of_ratio_safety_wit_9 : ratio_safety_wit_9.
Axiom proof_of_ratio_safety_wit_10 : ratio_safety_wit_10.
Axiom proof_of_ratio_safety_wit_11 : ratio_safety_wit_11.
Axiom proof_of_ratio_safety_wit_12 : ratio_safety_wit_12.
Axiom proof_of_ratio_safety_wit_13 : ratio_safety_wit_13.
Axiom proof_of_ratio_safety_wit_14 : ratio_safety_wit_14.
Axiom proof_of_ratio_safety_wit_15 : ratio_safety_wit_15.
Axiom proof_of_ratio_safety_wit_16 : ratio_safety_wit_16.
Axiom proof_of_ratio_safety_wit_17 : ratio_safety_wit_17.
Axiom proof_of_ratio_safety_wit_18 : ratio_safety_wit_18.
Axiom proof_of_ratio_entail_wit_1 : ratio_entail_wit_1.
Axiom proof_of_ratio_entail_wit_2 : ratio_entail_wit_2.
Axiom proof_of_ratio_entail_wit_3_1 : ratio_entail_wit_3_1.
Axiom proof_of_ratio_entail_wit_3_2 : ratio_entail_wit_3_2.
Axiom proof_of_ratio_entail_wit_3_3 : ratio_entail_wit_3_3.
Axiom proof_of_ratio_entail_wit_3_4 : ratio_entail_wit_3_4.
Axiom proof_of_ratio_entail_wit_4 : ratio_entail_wit_4.
Axiom proof_of_ratio_return_wit_1 : ratio_return_wit_1.
Axiom proof_of_ratio_partial_solve_wit_1 : ratio_partial_solve_wit_1.

End VC_Correct.
