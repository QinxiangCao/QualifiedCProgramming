From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as n), (_ as m)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  emp))
  (fun '((_ as n), (_ as m)) retval =>
  (“ (Spec n m retval ) ”
  &&  emp))
  F.
End solver.
Module gcdll.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (retval = (GcdValue (a) (b))) ”
  &&  emp))
  F.
End gcdll.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module gcdll.
Definition default : Assertion :=
  func_ptr_spec ( &( "gcdll" ) ) Specs.gcdll.default.
End gcdll.
End FnPtrSpec.

(*----- Function gcdll -----*)

Definition gcdll_safety_wit_1 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  ((( &( "t" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a_2)
  **  ((( &( "b" ) )) # Int64  |-> b_2)
|--
  “ ((a_2 <> (INT64_MIN)) \/ (b_2 <> (-1))) ”
  &&  “ (b_2 <> 0) ”
.

Definition gcdll_entail_wit_1 :=
forall (a: Z) (b: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)),
  TT && emp 
|--
  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ ((GcdValue (a) (b)) = (GcdValue (a) (b))) ”
  &&  emp
.

Definition gcdll_entail_wit_2 :=
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  TT && emp 
|--
  “ (1 <= b_2) ”
  &&  “ (b_2 <= 1000000000) ”
  &&  “ (0 <= (a_2 % ( b_2 ) )) ”
  &&  “ ((a_2 % ( b_2 ) ) <= 1000000000) ”
  &&  “ ((GcdValue (b_2) ((a_2 % ( b_2 ) ))) = (GcdValue (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  TT && emp 
|--
  “ ((GcdValue (b_2) ((a_2 % ( b_2 ) ))) = (GcdValue (a) (b))) ”
  &&  “ ((a_2 % ( b_2 ) ) <= 1000000000) ”
  &&  “ (0 <= (a_2 % ( b_2 ) )) ”
  &&  emp
).

Definition gcdll_entail_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  ((GcdValue (b_2) ((a_2 % ( b_2 ) ))) = (GcdValue (a) (b)))
.

Definition gcdll_entail_wit_2_split_goal_2 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  ((a_2 % ( b_2 ) ) <= 1000000000)
.

Definition gcdll_entail_wit_2_split_goal_3 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 <> 0)),
  (0 <= (a_2 % ( b_2 ) ))
.

Definition gcdll_return_wit_1 :=
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = 0)),
  TT && emp 
|--
  “ (a_2 = (GcdValue (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = 0)),
  TT && emp 
|--
  “ (a_2 = (GcdValue (a) (b))) ”
  &&  emp
).

Definition gcdll_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (1 <= a_2)) (PreH2 : (a_2 <= 1000000000)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= 1000000000)) (PreH5 : ((GcdValue (a_2) (b_2)) = (GcdValue (a) (b)))) (PreH6 : (b_2 = 0)),
  (a_2 = (GcdValue (a) (b)))
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
(
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ ((m <> (INT64_MIN)) \/ (retval <> (-1))) ”
  &&  “ (retval <> 0) ”
) \/
(
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ ((m <> (INT64_MIN)) \/ (retval <> (-1))) ”
  &&  “ (retval <> 0) ”
).

Definition solver_safety_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ ((m <> (INT64_MIN)) \/ (retval <> (-1))) ”
.

Definition solver_safety_wit_1_split_goal_2 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (retval <> 0) ”
.

Definition solver_safety_wit_2 :=
(
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)),
  ((( &( "d" ) )) # Int64  |-> (m ÷ retval ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (((m ÷ retval ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((m ÷ retval ) - 1 )) ”
) \/
(
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)),
  ((( &( "d" ) )) # Int64  |-> (m ÷ retval ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (((m ÷ retval ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((m ÷ retval ) - 1 )) ”
).

Definition solver_safety_wit_2_split_goal_1 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)),
  ((( &( "d" ) )) # Int64  |-> (m ÷ retval ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (((m ÷ retval ) - 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_2_split_goal_2 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)),
  ((( &( "d" ) )) # Int64  |-> (m ÷ retval ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ ((INT64_MIN) <= ((m ÷ retval ) - 1 )) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)),
  ((( &( "d" ) )) # Int64  |-> (m ÷ retval ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (m ÷ retval ) ((m ÷ retval ) - 1 )) <> 0)),
  ((( &( "d" ) )) # Int64  |-> (m ÷ retval ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (m ÷ retval ) ((m ÷ retval ) - 1 )) <> 0)),
  ((( &( "d" ) )) # Int64  |-> (m ÷ retval ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (m ÷ retval ) ((m ÷ retval ) - 1 )) = 0)),
  ((( &( "d" ) )) # Int64  |-> (m ÷ retval ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ ((n <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (m ÷ retval ) ((m ÷ retval ) - 1 )) = 0)),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "d" ) )) # Int64  |-> (m ÷ retval ))
  **  ((( &( "n" ) )) # Int64  |-> (n % ( m ) ))
  **  ((( &( "m" ) )) # Int64  |-> m)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (m: Z) (d: Z) (n_2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (m ÷ (GcdValue (n) (m)) ))) (PreH6 : (PowerOfTwo d )) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (n % ( m ) ) m n_2 answer )) (PreH12 : (n_2 <> 0)),
  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ ((answer + n_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer + n_2 )) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (m: Z) (d: Z) (n_2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (m ÷ (GcdValue (n) (m)) ))) (PreH6 : (PowerOfTwo d )) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (n % ( m ) ) m n_2 answer )) (PreH12 : (n_2 <> 0)),
  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + n_2 ))
|--
  “ (((2 * n_2 ) <> (INT64_MIN)) \/ (m <> (-1))) ”
  &&  “ (m <> 0) ”
.

Definition solver_safety_wit_10 :=
forall (n: Z) (m: Z) (d: Z) (n_2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (m ÷ (GcdValue (n) (m)) ))) (PreH6 : (PowerOfTwo d )) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (n % ( m ) ) m n_2 answer )) (PreH12 : (n_2 <> 0)),
  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + n_2 ))
|--
  “ ((2 * n_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * n_2 )) ”
.

Definition solver_safety_wit_11 :=
forall (n: Z) (m: Z) (d: Z) (n_2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (m ÷ (GcdValue (n) (m)) ))) (PreH6 : (PowerOfTwo d )) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (n % ( m ) ) m n_2 answer )) (PreH12 : (n_2 <> 0)),
  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "d" ) )) # Int64  |-> d)
  **  ((( &( "n" ) )) # Int64  |-> n_2)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + n_2 ))
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (m ÷ retval ) ((m ÷ retval ) - 1 )) = 0)),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ ((m ÷ retval ) = (m ÷ (GcdValue (n) (m)) )) ”
  &&  “ (PowerOfTwo (m ÷ retval ) ) ”
  &&  “ (0 <= (n % ( m ) )) ”
  &&  “ ((n % ( m ) ) < m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 30000000000) ”
  &&  “ (DyadicRemainderPrefix (n % ( m ) ) m (n % ( m ) ) 0 ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (m ÷ retval ) ((m ÷ retval ) - 1 )) = 0)),
  TT && emp 
|--
  “ (DyadicRemainderPrefix (n % ( m ) ) m (n % ( m ) ) 0 ) ”
  &&  “ ((n % ( m ) ) < m) ”
  &&  “ (0 <= (n % ( m ) )) ”
  &&  “ (PowerOfTwo (m ÷ retval ) ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (m ÷ retval ) ((m ÷ retval ) - 1 )) = 0)),
  (DyadicRemainderPrefix (n % ( m ) ) m (n % ( m ) ) 0 )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (m ÷ retval ) ((m ÷ retval ) - 1 )) = 0)),
  ((n % ( m ) ) < m)
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (m ÷ retval ) ((m ÷ retval ) - 1 )) = 0)),
  (0 <= (n % ( m ) ))
.

Definition solver_entail_wit_1_split_goal_4 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (m ÷ retval ) ((m ÷ retval ) - 1 )) = 0)),
  (PowerOfTwo (m ÷ retval ) )
.

Definition solver_entail_wit_2 :=
(
forall (n: Z) (m: Z) (d: Z) (n_2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (m ÷ (GcdValue (n) (m)) ))) (PreH6 : (PowerOfTwo d )) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (n % ( m ) ) m n_2 answer )) (PreH12 : (n_2 <> 0)),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (d = (m ÷ (GcdValue (n) (m)) )) ”
  &&  “ (PowerOfTwo d ) ”
  &&  “ (0 <= ((2 * n_2 ) % ( m ) )) ”
  &&  “ (((2 * n_2 ) % ( m ) ) < m) ”
  &&  “ (0 <= (answer + n_2 )) ”
  &&  “ ((answer + n_2 ) <= 30000000000) ”
  &&  “ (DyadicRemainderPrefix (n % ( m ) ) m ((2 * n_2 ) % ( m ) ) (answer + n_2 ) ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (d: Z) (n_2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (m ÷ (GcdValue (n) (m)) ))) (PreH6 : (PowerOfTwo d )) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (n % ( m ) ) m n_2 answer )) (PreH12 : (n_2 <> 0)),
  TT && emp 
|--
  “ (DyadicRemainderPrefix (n % ( m ) ) m ((2 * n_2 ) % ( m ) ) (answer + n_2 ) ) ”
  &&  “ ((answer + n_2 ) <= 30000000000) ”
  &&  “ (((2 * n_2 ) % ( m ) ) < m) ”
  &&  “ (0 <= ((2 * n_2 ) % ( m ) )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (n: Z) (m: Z) (d: Z) (n_2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (m ÷ (GcdValue (n) (m)) ))) (PreH6 : (PowerOfTwo d )) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (n % ( m ) ) m n_2 answer )) (PreH12 : (n_2 <> 0)),
  (DyadicRemainderPrefix (n % ( m ) ) m ((2 * n_2 ) % ( m ) ) (answer + n_2 ) )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (n: Z) (m: Z) (d: Z) (n_2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (m ÷ (GcdValue (n) (m)) ))) (PreH6 : (PowerOfTwo d )) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (n % ( m ) ) m n_2 answer )) (PreH12 : (n_2 <> 0)),
  ((answer + n_2 ) <= 30000000000)
.

Definition solver_entail_wit_2_split_goal_3 :=
forall (n: Z) (m: Z) (d: Z) (n_2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (m ÷ (GcdValue (n) (m)) ))) (PreH6 : (PowerOfTwo d )) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (n % ( m ) ) m n_2 answer )) (PreH12 : (n_2 <> 0)),
  (((2 * n_2 ) % ( m ) ) < m)
.

Definition solver_entail_wit_2_split_goal_4 :=
forall (n: Z) (m: Z) (d: Z) (n_2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (m ÷ (GcdValue (n) (m)) ))) (PreH6 : (PowerOfTwo d )) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (n % ( m ) ) m n_2 answer )) (PreH12 : (n_2 <> 0)),
  (0 <= ((2 * n_2 ) % ( m ) ))
.

Definition solver_return_wit_1 :=
(
forall (n: Z) (m: Z) (d: Z) (n_2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (m ÷ (GcdValue (n) (m)) ))) (PreH6 : (PowerOfTwo d )) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (n % ( m ) ) m n_2 answer )) (PreH12 : (n_2 = 0)),
  TT && emp 
|--
  “ (Spec n m answer ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (d: Z) (n_2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (m ÷ (GcdValue (n) (m)) ))) (PreH6 : (PowerOfTwo d )) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (n % ( m ) ) m n_2 answer )) (PreH12 : (n_2 = 0)),
  TT && emp 
|--
  “ (Spec n m answer ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (d: Z) (n_2: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (d = (m ÷ (GcdValue (n) (m)) ))) (PreH6 : (PowerOfTwo d )) (PreH7 : (0 <= n_2)) (PreH8 : (n_2 < m)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 30000000000)) (PreH11 : (DyadicRemainderPrefix (n % ( m ) ) m n_2 answer )) (PreH12 : (n_2 = 0)),
  (Spec n m answer )
.

Definition solver_return_wit_2 :=
(
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (m ÷ retval ) ((m ÷ retval ) - 1 )) <> 0)),
  TT && emp 
|--
  “ (Spec n m (-1) ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (m ÷ retval ) ((m ÷ retval ) - 1 )) <> 0)),
  TT && emp 
|--
  “ (Spec n m (-1) ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (GcdValue (n) (m)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((Z.land (m ÷ retval ) ((m ÷ retval ) - 1 )) <> 0)),
  (Spec n m (-1) )
.

Definition solver_partial_solve_wit_1 :=
forall (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_gcdll_safety_wit_1 : gcdll_safety_wit_1.
Axiom proof_of_gcdll_entail_wit_1 : gcdll_entail_wit_1.
Axiom proof_of_gcdll_entail_wit_2 : gcdll_entail_wit_2.
Axiom proof_of_gcdll_return_wit_1 : gcdll_return_wit_1.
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.

End VC_Correct.
