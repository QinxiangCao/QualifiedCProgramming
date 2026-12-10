From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32], i64)%ctype :=
  fun F =>
HoareFun ([i32; i32], i64)%ctype
  (fun '((_ as n), (_ as m)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 2000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 2000000) ”
  &&  emp))
  (fun '((_ as n), (_ as m)) retval =>
  (“ (Spec n m retval ) ”
  &&  emp))
  F.
End solver.
Module gcd_int.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ (1 <= a) ”
  &&  “ (a <= 2000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 2000000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (retval = (RCgcd (a) (b))) ”
  &&  emp))
  F.
End gcd_int.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module gcd_int.
Definition default : Assertion :=
  func_ptr_spec ( &( "gcd_int" ) ) Specs.gcd_int.default.
End gcd_int.
End FnPtrSpec.

(*----- Function gcd_int -----*)

Definition gcd_int_safety_wit_1 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 <> 0)),
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "b" ) )) # Int  |-> b_2)
|--
  “ ((a_2 <> (INT_MIN)) \/ (b_2 <> (-1))) ”
  &&  “ (b_2 <> 0) ”
.

Definition gcd_int_entail_wit_1 :=
forall (a: Z) (b: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 2000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 2000000)),
  TT && emp 
|--
  “ (0 <= a) ”
  &&  “ (a <= 2000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 2000000) ”
  &&  “ ((RCgcd (a) (b)) = (RCgcd (a) (b))) ”
  &&  emp
.

Definition gcd_int_entail_wit_2 :=
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 <> 0)),
  TT && emp 
|--
  “ (0 <= b_2) ”
  &&  “ (b_2 <= 2000000) ”
  &&  “ (0 <= (a_2 % ( b_2 ) )) ”
  &&  “ ((a_2 % ( b_2 ) ) <= 2000000) ”
  &&  “ ((RCgcd (b_2) ((a_2 % ( b_2 ) ))) = (RCgcd (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 <> 0)),
  TT && emp 
|--
  “ ((RCgcd (b_2) ((a_2 % ( b_2 ) ))) = (RCgcd (a) (b))) ”
  &&  “ ((a_2 % ( b_2 ) ) <= 2000000) ”
  &&  “ (0 <= (a_2 % ( b_2 ) )) ”
  &&  emp
).

Definition gcd_int_entail_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 <> 0)),
  ((RCgcd (b_2) ((a_2 % ( b_2 ) ))) = (RCgcd (a) (b)))
.

Definition gcd_int_entail_wit_2_split_goal_2 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 <> 0)),
  ((a_2 % ( b_2 ) ) <= 2000000)
.

Definition gcd_int_entail_wit_2_split_goal_3 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 <> 0)),
  (0 <= (a_2 % ( b_2 ) ))
.

Definition gcd_int_return_wit_1 :=
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 = 0)),
  TT && emp 
|--
  “ (a_2 = (RCgcd (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 = 0)),
  TT && emp 
|--
  “ (a_2 = (RCgcd (a) (b))) ”
  &&  emp
).

Definition gcd_int_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (0 <= a_2)) (PreH2 : (a_2 <= 2000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 2000000)) (PreH5 : ((RCgcd (a_2) (b_2)) = (RCgcd (a) (b)))) (PreH6 : (b_2 = 0)),
  (a_2 = (RCgcd (a) (b)))
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)),
  ((( &( "ans" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)),
  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (m: Z) (p: Z) (ans: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)) (PreH5 : (1 <= p)) (PreH6 : (p <= 1415)) (PreH7 : (0 <= ans)) (PreH8 : (ans <= (2000000 * ((p - 1 ) * 1415 ) ))) (PreH9 : (RCProgress n m p 1 ans )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((p * p ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (p * p )) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (m: Z) (p: Z) (ans: Z)  (PreH1 : ((p * p ) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : (0 <= ans)) (PreH9 : (ans <= (2000000 * ((p - 1 ) * 1415 ) ))) (PreH10 : (RCProgress n m p 1 ans )),
  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)) (PreH5 : (1 <= p)) (PreH6 : (p <= 1415)) (PreH7 : ((p * p ) < n)) (PreH8 : (1 <= q)) (PreH9 : (q <= 1415)) (PreH10 : (0 <= ans)) (PreH11 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH12 : (RCProgress n m p q ans )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((q * q ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (q * q )) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : (retval = (RCgcd (p) (q)))) (PreH2 : ((q * q ) < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 2000000)) (PreH7 : (1 <= p)) (PreH8 : (p <= 1415)) (PreH9 : ((p * p ) < n)) (PreH10 : (1 <= q)) (PreH11 : (q <= 1415)) (PreH12 : (0 <= ans)) (PreH13 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH14 : (RCProgress n m p q ans )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) < (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((n <> (INT_MIN)) \/ (p <> (-1))) ”
  &&  “ (p <> 0) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q ) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p ) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : (0 <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH15 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((m <> (INT_MIN)) \/ (q <> (-1))) ”
  &&  “ (q <> 0) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q ) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p ) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : (0 <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH15 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((n <> (INT_MIN)) \/ (p <> (-1))) ”
  &&  “ (p <> 0) ”
.

Definition solver_safety_wit_10 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) >= (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((m <> (INT_MIN)) \/ (q <> (-1))) ”
  &&  “ (q <> 0) ”
.

Definition solver_safety_wit_11 :=
(
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) < (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |-> (n ÷ p ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((ans + ((n ÷ p ) ÷ (p + q ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (ans + ((n ÷ p ) ÷ (p + q ) ) )) ”
) \/
(
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) < (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |-> (n ÷ p ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((ans + ((n ÷ p ) ÷ (p + q ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (ans + ((n ÷ p ) ÷ (p + q ) ) )) ”
).

Definition solver_safety_wit_11_split_goal_1 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) < (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |-> (n ÷ p ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((ans + ((n ÷ p ) ÷ (p + q ) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_11_split_goal_2 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) < (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |-> (n ÷ p ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((INT64_MIN) <= (ans + ((n ÷ p ) ÷ (p + q ) ) )) ”
.

Definition solver_safety_wit_12 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) < (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |-> (n ÷ p ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ (((n ÷ p ) <> (INT_MIN)) \/ ((p + q ) <> (-1))) ”
  &&  “ ((p + q ) <> 0) ”
.

Definition solver_safety_wit_13 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) < (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |-> (n ÷ p ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((p + q ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + q )) ”
.

Definition solver_safety_wit_14 :=
(
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) >= (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |-> (m ÷ q ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((ans + ((m ÷ q ) ÷ (p + q ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (ans + ((m ÷ q ) ÷ (p + q ) ) )) ”
) \/
(
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) >= (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |-> (m ÷ q ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((ans + ((m ÷ q ) ÷ (p + q ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (ans + ((m ÷ q ) ÷ (p + q ) ) )) ”
).

Definition solver_safety_wit_14_split_goal_1 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) >= (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |-> (m ÷ q ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((ans + ((m ÷ q ) ÷ (p + q ) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_14_split_goal_2 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) >= (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |-> (m ÷ q ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((INT64_MIN) <= (ans + ((m ÷ q ) ÷ (p + q ) ) )) ”
.

Definition solver_safety_wit_15 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) >= (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |-> (m ÷ q ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ (((m ÷ q ) <> (INT_MIN)) \/ ((p + q ) <> (-1))) ”
  &&  “ ((p + q ) <> 0) ”
.

Definition solver_safety_wit_16 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) >= (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "lim" ) )) # Int  |-> (m ÷ q ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((p + q ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + q )) ”
.

Definition solver_safety_wit_17 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z)  (PreH1 : ((q * q ) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((p * p ) < n)) (PreH9 : (1 <= q)) (PreH10 : (q <= 1415)) (PreH11 : (0 <= ans)) (PreH12 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH13 : (RCProgress n m p q ans )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solver_safety_wit_18 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z)  (PreH1 : ((q * q ) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((p * p ) < n)) (PreH9 : (1 <= q)) (PreH10 : (q <= 1415)) (PreH11 : (0 <= ans)) (PreH12 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH13 : (RCProgress n m p q ans )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) < (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> (ans + ((n ÷ p ) ÷ (p + q ) ) ))
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition solver_safety_wit_20 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) < (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> (ans + ((n ÷ p ) ÷ (p + q ) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_21 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) >= (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> (ans + ((m ÷ q ) ÷ (p + q ) ) ))
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition solver_safety_wit_22 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) >= (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> (ans + ((m ÷ q ) ÷ (p + q ) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_23 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q ) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p ) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : (0 <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH15 : (RCProgress n m p q ans )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition solver_safety_wit_24 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q ) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p ) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : (0 <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH15 : (RCProgress n m p q ans )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 2000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 2000000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 1415) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (2000000 * ((1 - 1 ) * 1415 ) )) ”
  &&  “ (RCProgress n m 1 1 0 ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)),
  TT && emp 
|--
  “ (RCProgress n m 1 1 0 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 2000000)),
  (RCProgress n m 1 1 0 )
.

Definition solver_entail_wit_2 :=
forall (n: Z) (m: Z) (p: Z) (ans: Z)  (PreH1 : ((p * p ) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : (0 <= ans)) (PreH9 : (ans <= (2000000 * ((p - 1 ) * 1415 ) ))) (PreH10 : (RCProgress n m p 1 ans )),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 2000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 2000000) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= 1415) ”
  &&  “ ((p * p ) < n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 1415) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (2000000 * (((p - 1 ) * 1415 ) + (1 - 1 ) ) )) ”
  &&  “ (RCProgress n m p 1 ans ) ”
  &&  emp
.

Definition solver_entail_wit_3 :=
(
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z)  (PreH1 : ((q * q ) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((p * p ) < n)) (PreH9 : (1 <= q)) (PreH10 : (q <= 1415)) (PreH11 : (0 <= ans)) (PreH12 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH13 : (RCProgress n m p q ans )),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 2000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 2000000) ”
  &&  “ (1 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= 1415) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (2000000 * (((p + 1 ) - 1 ) * 1415 ) )) ”
  &&  “ (RCProgress n m (p + 1 ) 1 ans ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z)  (PreH1 : ((q * q ) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((p * p ) < n)) (PreH9 : (1 <= q)) (PreH10 : (q <= 1415)) (PreH11 : (0 <= ans)) (PreH12 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH13 : (RCProgress n m p q ans )),
  TT && emp 
|--
  “ (RCProgress n m (p + 1 ) 1 ans ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z)  (PreH1 : ((q * q ) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((p * p ) < n)) (PreH9 : (1 <= q)) (PreH10 : (q <= 1415)) (PreH11 : (0 <= ans)) (PreH12 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH13 : (RCProgress n m p q ans )),
  (RCProgress n m (p + 1 ) 1 ans )
.

Definition solver_entail_wit_4_1 :=
(
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) < (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 2000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 2000000) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= 1415) ”
  &&  “ ((p * p ) < n) ”
  &&  “ (1 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= 1415) ”
  &&  “ (0 <= (ans + ((n ÷ p ) ÷ (p + q ) ) )) ”
  &&  “ ((ans + ((n ÷ p ) ÷ (p + q ) ) ) <= (2000000 * (((p - 1 ) * 1415 ) + ((q + 1 ) - 1 ) ) )) ”
  &&  “ (RCProgress n m p (q + 1 ) (ans + ((n ÷ p ) ÷ (p + q ) ) ) ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) < (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  TT && emp 
|--
  “ (RCProgress n m p (q + 1 ) (ans + ((n ÷ p ) ÷ (p + q ) ) ) ) ”
  &&  “ ((ans + ((n ÷ p ) ÷ (p + q ) ) ) <= (2000000 * (((p - 1 ) * 1415 ) + ((q + 1 ) - 1 ) ) )) ”
  &&  “ (0 <= (ans + ((n ÷ p ) ÷ (p + q ) ) )) ”
  &&  emp
).

Definition solver_entail_wit_4_1_split_goal_1 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) < (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  (RCProgress n m p (q + 1 ) (ans + ((n ÷ p ) ÷ (p + q ) ) ) )
.

Definition solver_entail_wit_4_1_split_goal_2 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) < (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((ans + ((n ÷ p ) ÷ (p + q ) ) ) <= (2000000 * (((p - 1 ) * 1415 ) + ((q + 1 ) - 1 ) ) ))
.

Definition solver_entail_wit_4_1_split_goal_3 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) < (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  (0 <= (ans + ((n ÷ p ) ÷ (p + q ) ) ))
.

Definition solver_entail_wit_4_2 :=
(
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) >= (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 2000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 2000000) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= 1415) ”
  &&  “ ((p * p ) < n) ”
  &&  “ (1 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= 1415) ”
  &&  “ (0 <= (ans + ((m ÷ q ) ÷ (p + q ) ) )) ”
  &&  “ ((ans + ((m ÷ q ) ÷ (p + q ) ) ) <= (2000000 * (((p - 1 ) * 1415 ) + ((q + 1 ) - 1 ) ) )) ”
  &&  “ (RCProgress n m p (q + 1 ) (ans + ((m ÷ q ) ÷ (p + q ) ) ) ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) >= (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  TT && emp 
|--
  “ (RCProgress n m p (q + 1 ) (ans + ((m ÷ q ) ÷ (p + q ) ) ) ) ”
  &&  “ ((ans + ((m ÷ q ) ÷ (p + q ) ) ) <= (2000000 * (((p - 1 ) * 1415 ) + ((q + 1 ) - 1 ) ) )) ”
  &&  “ (0 <= (ans + ((m ÷ q ) ÷ (p + q ) ) )) ”
  &&  emp
).

Definition solver_entail_wit_4_2_split_goal_1 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) >= (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  (RCProgress n m p (q + 1 ) (ans + ((m ÷ q ) ÷ (p + q ) ) ) )
.

Definition solver_entail_wit_4_2_split_goal_2 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) >= (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  ((ans + ((m ÷ q ) ÷ (p + q ) ) ) <= (2000000 * (((p - 1 ) * 1415 ) + ((q + 1 ) - 1 ) ) ))
.

Definition solver_entail_wit_4_2_split_goal_3 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : ((n ÷ p ) >= (m ÷ q ))) (PreH2 : (retval = 1)) (PreH3 : (retval = (RCgcd (p) (q)))) (PreH4 : ((q * q ) < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 2000000)) (PreH9 : (1 <= p)) (PreH10 : (p <= 1415)) (PreH11 : ((p * p ) < n)) (PreH12 : (1 <= q)) (PreH13 : (q <= 1415)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH16 : (RCProgress n m p q ans )),
  (0 <= (ans + ((m ÷ q ) ÷ (p + q ) ) ))
.

Definition solver_entail_wit_4_3 :=
(
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q ) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p ) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : (0 <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH15 : (RCProgress n m p q ans )),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 2000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 2000000) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= 1415) ”
  &&  “ ((p * p ) < n) ”
  &&  “ (1 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= 1415) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (2000000 * (((p - 1 ) * 1415 ) + ((q + 1 ) - 1 ) ) )) ”
  &&  “ (RCProgress n m p (q + 1 ) ans ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q ) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p ) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : (0 <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH15 : (RCProgress n m p q ans )),
  TT && emp 
|--
  “ (RCProgress n m p (q + 1 ) ans ) ”
  &&  emp
).

Definition solver_entail_wit_4_3_split_goal_1 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = (RCgcd (p) (q)))) (PreH3 : ((q * q ) < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 2000000)) (PreH8 : (1 <= p)) (PreH9 : (p <= 1415)) (PreH10 : ((p * p ) < n)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1415)) (PreH13 : (0 <= ans)) (PreH14 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH15 : (RCProgress n m p q ans )),
  (RCProgress n m p (q + 1 ) ans )
.

Definition solver_return_wit_1 :=
(
forall (n: Z) (m: Z) (p: Z) (ans: Z)  (PreH1 : ((p * p ) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : (0 <= ans)) (PreH9 : (ans <= (2000000 * ((p - 1 ) * 1415 ) ))) (PreH10 : (RCProgress n m p 1 ans )),
  TT && emp 
|--
  “ (Spec n m ans ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (p: Z) (ans: Z)  (PreH1 : ((p * p ) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : (0 <= ans)) (PreH9 : (ans <= (2000000 * ((p - 1 ) * 1415 ) ))) (PreH10 : (RCProgress n m p 1 ans )),
  TT && emp 
|--
  “ (Spec n m ans ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (p: Z) (ans: Z)  (PreH1 : ((p * p ) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : (0 <= ans)) (PreH9 : (ans <= (2000000 * ((p - 1 ) * 1415 ) ))) (PreH10 : (RCProgress n m p 1 ans )),
  (Spec n m ans )
.

Definition solver_partial_solve_wit_1 :=
forall (n: Z) (m: Z) (p: Z) (q: Z) (ans: Z)  (PreH1 : ((q * q ) < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 2000000)) (PreH6 : (1 <= p)) (PreH7 : (p <= 1415)) (PreH8 : ((p * p ) < n)) (PreH9 : (1 <= q)) (PreH10 : (q <= 1415)) (PreH11 : (0 <= ans)) (PreH12 : (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) ))) (PreH13 : (RCProgress n m p q ans )),
  TT && emp 
|--
  “ (1 <= p) ”
  &&  “ (p <= 2000000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 2000000) ”
  &&  “ ((q * q ) < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 2000000) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= 1415) ”
  &&  “ ((p * p ) < n) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 1415) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (2000000 * (((p - 1 ) * 1415 ) + (q - 1 ) ) )) ”
  &&  “ (RCProgress n m p q ans ) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_gcd_int_safety_wit_1 : gcd_int_safety_wit_1.
Axiom proof_of_gcd_int_entail_wit_1 : gcd_int_entail_wit_1.
Axiom proof_of_gcd_int_entail_wit_2 : gcd_int_entail_wit_2.
Axiom proof_of_gcd_int_return_wit_1 : gcd_int_return_wit_1.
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
Axiom proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Axiom proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Axiom proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.

End VC_Correct.
