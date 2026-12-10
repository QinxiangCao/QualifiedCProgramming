From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64; i64], i64)%ctype
  (fun '((_ as n), ((_ as l), ((_ as r), (_ as k)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= n) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  emp))
  (fun '((_ as n), ((_ as l), ((_ as r), (_ as k)))) retval =>
  (“ (Spec n l r k retval ) ”
  &&  emp))
  F.
End solver.
Module check.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64; i64; i64; i64;  * i64], void)%ctype :=
  fun F =>
ALL (old_best: Z),
HoareFun ([i64; i64; i64; i64; i64; i64; i64;  * i64], void)%ctype
  (fun '((_ as L), ((_ as R_2), ((_ as q), ((_ as n), ((_ as x), ((_ as k), ((_ as add), (_ as best)))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  ((best) # Int64  |-> old_best)))
  (fun '((_ as L), ((_ as R_2), ((_ as q), ((_ as n), ((_ as x), ((_ as k), ((_ as add), (_ as best)))))))) (_ : unit) =>
  (EX (new_best: Z) ,
  “ ((-1) <= new_best) ”
  &&  “ (new_best <= n) ”
  &&  “ (CandySearchBlock n x k L R_2 (add + 1 ) new_best ) ”
  &&  ((best) # Int64  |-> new_best)))
  F.
End check.
Module ceildiv.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ ((-1000000000000) <= a) ”
  &&  “ (a <= 1000000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (((retval - 1 ) * b ) < a) ”
  &&  “ (a <= (retval * b )) ”
  &&  emp))
  F.
End ceildiv.
Module minll.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ ((-1000000000000) <= a) ”
  &&  “ (a <= 1000000000000) ”
  &&  “ ((-1000000000000) <= b) ”
  &&  “ (b <= 1000000000000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (MinResult a b retval ) ”
  &&  emp))
  F.
End minll.
Module maxll.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ ((-1000000000000) <= a) ”
  &&  “ (a <= 1000000000000) ”
  &&  “ ((-1000000000000) <= b) ”
  &&  “ (b <= 1000000000000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (MaxResult a b retval ) ”
  &&  emp))
  F.
End maxll.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module check.
Definition default : Assertion :=
  func_ptr_spec ( &( "check" ) ) Specs.check.default.
End check.
Module ceildiv.
Definition default : Assertion :=
  func_ptr_spec ( &( "ceildiv" ) ) Specs.ceildiv.default.
End ceildiv.
Module minll.
Definition default : Assertion :=
  func_ptr_spec ( &( "minll" ) ) Specs.minll.default.
End minll.
Module maxll.
Definition default : Assertion :=
  func_ptr_spec ( &( "maxll" ) ) Specs.maxll.default.
End maxll.
End FnPtrSpec.

(*----- Function maxll -----*)

Definition maxll_return_wit_1 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a > b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)),
  TT && emp 
|--
  “ (MaxResult a b a ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a > b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)),
  TT && emp 
|--
  “ (MaxResult a b a ) ”
  &&  emp
).

Definition maxll_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a > b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)),
  (MaxResult a b a )
.

Definition maxll_return_wit_2 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a <= b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)),
  TT && emp 
|--
  “ (MaxResult a b b ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a <= b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)),
  TT && emp 
|--
  “ (MaxResult a b b ) ”
  &&  emp
).

Definition maxll_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a <= b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)),
  (MaxResult a b b )
.

(*----- Function minll -----*)

Definition minll_return_wit_1 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a < b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)),
  TT && emp 
|--
  “ (MinResult a b a ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a < b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)),
  TT && emp 
|--
  “ (MinResult a b a ) ”
  &&  emp
).

Definition minll_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a < b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)),
  (MinResult a b a )
.

Definition minll_return_wit_2 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)),
  TT && emp 
|--
  “ (MinResult a b b ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)),
  TT && emp 
|--
  “ (MinResult a b b ) ”
  &&  emp
).

Definition minll_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : ((-1000000000000) <= b)) (PreH5 : (b <= 1000000000000)),
  (MinResult a b b )
.

(*----- Function ceildiv -----*)

Definition ceildiv_safety_wit_1 :=
forall (a: Z) (b: Z)  (PreH1 : ((-1000000000000) <= a)) (PreH2 : (a <= 1000000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000000)),
  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ceildiv_safety_wit_2 :=
forall (a: Z) (b: Z)  (PreH1 : (a <= 0)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)),
  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
|--
  “ ((a <> (INT64_MIN)) \/ (b <> (-1))) ”
  &&  “ (b <> 0) ”
.

Definition ceildiv_safety_wit_3 :=
forall (a: Z) (b: Z)  (PreH1 : (a > 0)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)),
  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
|--
  “ ((((a + b ) - 1 ) <> (INT64_MIN)) \/ (b <> (-1))) ”
  &&  “ (b <> 0) ”
.

Definition ceildiv_safety_wit_4 :=
forall (a: Z) (b: Z)  (PreH1 : (a > 0)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)),
  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
|--
  “ (((a + b ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((a + b ) - 1 )) ”
.

Definition ceildiv_safety_wit_5 :=
forall (a: Z) (b: Z)  (PreH1 : (a > 0)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)),
  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
|--
  “ ((a + b ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (a + b )) ”
.

Definition ceildiv_safety_wit_6 :=
forall (a: Z) (b: Z)  (PreH1 : (a > 0)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)),
  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "b" ) )) # Int64  |-> b)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ceildiv_return_wit_1 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a > 0)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)),
  TT && emp 
|--
  “ ((((((a + b ) - 1 ) ÷ b ) - 1 ) * b ) < a) ”
  &&  “ (a <= ((((a + b ) - 1 ) ÷ b ) * b )) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a > 0)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)),
  TT && emp 
|--
  “ (a <= ((((a + b ) - 1 ) ÷ b ) * b )) ”
  &&  “ ((((((a + b ) - 1 ) ÷ b ) - 1 ) * b ) < a) ”
  &&  emp
).

Definition ceildiv_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a > 0)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)),
  (a <= ((((a + b ) - 1 ) ÷ b ) * b ))
.

Definition ceildiv_return_wit_1_split_goal_2 :=
forall (a: Z) (b: Z)  (PreH1 : (a > 0)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)),
  ((((((a + b ) - 1 ) ÷ b ) - 1 ) * b ) < a)
.

Definition ceildiv_return_wit_2 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a <= 0)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)),
  TT && emp 
|--
  “ ((((a ÷ b ) - 1 ) * b ) < a) ”
  &&  “ (a <= ((a ÷ b ) * b )) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a <= 0)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)),
  TT && emp 
|--
  “ (a <= ((a ÷ b ) * b )) ”
  &&  “ ((((a ÷ b ) - 1 ) * b ) < a) ”
  &&  emp
).

Definition ceildiv_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a <= 0)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)),
  (a <= ((a ÷ b ) * b ))
.

Definition ceildiv_return_wit_2_split_goal_2 :=
forall (a: Z) (b: Z)  (PreH1 : (a <= 0)) (PreH2 : ((-1000000000000) <= a)) (PreH3 : (a <= 1000000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000000)),
  ((((a ÷ b ) - 1 ) * b ) < a)
.

(*----- Function check -----*)

Definition check_safety_wit_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= x)) (PreH4 : (x <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 100000000000)) (PreH7 : (n <= L)) (PreH8 : (L <= R_2)) (PreH9 : (R_2 <= (2 * n ))) (PreH10 : (0 <= q)) (PreH11 : (q <= (k - 1 ))) (PreH12 : (QuotientBlock k L R_2 q )) (PreH13 : ((-1) <= old_best)) (PreH14 : (old_best <= n)) (PreH15 : (0 <= add)) (PreH16 : (add <= 1)) (PreH17 : (CandySearchBlock n x k L R_2 add old_best )),
  ((( &( "c" ) )) # Int64  |->_)
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (((k - x ) + add ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((k - x ) + add )) ”
.

Definition check_safety_wit_2 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= x)) (PreH4 : (x <= n)) (PreH5 : (1 <= k)) (PreH6 : (k <= 100000000000)) (PreH7 : (n <= L)) (PreH8 : (L <= R_2)) (PreH9 : (R_2 <= (2 * n ))) (PreH10 : (0 <= q)) (PreH11 : (q <= (k - 1 ))) (PreH12 : (QuotientBlock k L R_2 q )) (PreH13 : ((-1) <= old_best)) (PreH14 : (old_best <= n)) (PreH15 : (0 <= add)) (PreH16 : (add <= 1)) (PreH17 : (CandySearchBlock n x k L R_2 add old_best )),
  ((( &( "c" ) )) # Int64  |->_)
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((k - x ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (k - x )) ”
.

Definition check_safety_wit_3 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (add = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n ))) (PreH11 : (0 <= q)) (PreH12 : (q <= (k - 1 ))) (PreH13 : (QuotientBlock k L R_2 q )) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : (0 <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best )) (PreH19 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((k - x ) + add ) <> (INT64_MIN)) \/ (q <> (-1))) ”
  &&  “ (q <> 0) ”
.

Definition check_safety_wit_4 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (add <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n ))) (PreH11 : (0 <= q)) (PreH12 : (q <= (k - 1 ))) (PreH13 : (QuotientBlock k L R_2 q )) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : (0 <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best )) (PreH19 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (((((k - x ) + add ) - 1 ) <> (INT64_MIN)) \/ (q <> (-1))) ”
  &&  “ (q <> 0) ”
.

Definition check_safety_wit_5 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (add <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n ))) (PreH11 : (0 <= q)) (PreH12 : (q <= (k - 1 ))) (PreH13 : (QuotientBlock k L R_2 q )) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : (0 <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best )) (PreH19 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((k - x ) + add ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((k - x ) + add ) - 1 )) ”
.

Definition check_safety_wit_6 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (add <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n ))) (PreH11 : (0 <= q)) (PreH12 : (q <= (k - 1 ))) (PreH13 : (QuotientBlock k L R_2 q )) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : (0 <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best )) (PreH19 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_7 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z)  (PreH1 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH2 : (add <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (QuotientBlock k L R_2 q )) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : (0 <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best )) (PreH20 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((k - x ) + add ) - x ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((k - x ) + add ) - x )) ”
.

Definition check_safety_wit_8 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z)  (PreH1 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH2 : (add = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (QuotientBlock k L R_2 q )) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : (0 <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best )) (PreH20 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((k - x ) + add ) - x ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((k - x ) + add ) - x )) ”
.

Definition check_safety_wit_9 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (add <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n ))) (PreH11 : (0 <= q)) (PreH12 : (q <= (k - 1 ))) (PreH13 : (QuotientBlock k L R_2 q )) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : (0 <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best )) (PreH19 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_10 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (add = 0)) (PreH2 : (((k - x ) + add ) >= 1)) (PreH3 : (add <> 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= x)) (PreH7 : (x <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (n <= L)) (PreH11 : (L <= R_2)) (PreH12 : (R_2 <= (2 * n ))) (PreH13 : (0 <= q)) (PreH14 : (q <= (k - 1 ))) (PreH15 : (QuotientBlock k L R_2 q )) (PreH16 : ((-1) <= old_best)) (PreH17 : (old_best <= n)) (PreH18 : (0 <= add)) (PreH19 : (add <= 1)) (PreH20 : (CandySearchBlock n x k L R_2 add old_best )) (PreH21 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ False ”
.

Definition check_safety_wit_11 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (add <> 0)) (PreH2 : (add = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (QuotientBlock k L R_2 q )) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : (0 <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best )) (PreH20 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ False ”
.

Definition check_safety_wit_12 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (add = 0)) (PreH2 : (add = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (QuotientBlock k L R_2 q )) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : (0 <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best )) (PreH20 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_safety_wit_13 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MaxResult L retval_2 retval_3 )) (PreH2 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH3 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH4 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH5 : (add <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n ))) (PreH15 : (0 <= q)) (PreH16 : (q <= (k - 1 ))) (PreH17 : (QuotientBlock k L R_2 q )) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (0 <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best )) (PreH23 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_3)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((q + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (q + 1 )) ”
.

Definition check_safety_wit_14 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MaxResult L retval_2 retval_3 )) (PreH2 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH3 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH4 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH5 : (add <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n ))) (PreH15 : (0 <= q)) (PreH16 : (q <= (k - 1 ))) (PreH17 : (QuotientBlock k L R_2 q )) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (0 <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best )) (PreH23 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_3)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((k - x ) + add ) + n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((k - x ) + add ) + n )) ”
.

Definition check_safety_wit_15 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MaxResult L retval_2 retval_3 )) (PreH2 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH3 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH4 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH5 : (add <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n ))) (PreH15 : (0 <= q)) (PreH16 : (q <= (k - 1 ))) (PreH17 : (QuotientBlock k L R_2 q )) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (0 <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best )) (PreH23 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_3)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_16 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MaxResult L retval_2 retval_3 )) (PreH2 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH3 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH4 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH5 : (add = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n ))) (PreH15 : (0 <= q)) (PreH16 : (q <= (k - 1 ))) (PreH17 : (QuotientBlock k L R_2 q )) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (0 <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best )) (PreH23 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_3)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((q + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (q + 1 )) ”
.

Definition check_safety_wit_17 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MaxResult L retval_2 retval_3 )) (PreH2 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH3 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH4 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH5 : (add = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n ))) (PreH15 : (0 <= q)) (PreH16 : (q <= (k - 1 ))) (PreH17 : (QuotientBlock k L R_2 q )) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (0 <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best )) (PreH23 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_3)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((k - x ) + add ) + n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((k - x ) + add ) + n )) ”
.

Definition check_safety_wit_18 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MaxResult L retval_2 retval_3 )) (PreH2 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH3 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH4 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH5 : (add = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n ))) (PreH15 : (0 <= q)) (PreH16 : (q <= (k - 1 ))) (PreH17 : (QuotientBlock k L R_2 q )) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (0 <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best )) (PreH23 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_3)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_19 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (((k - x ) + add ) <= x)) (PreH2 : (((k - x ) + add ) >= 0)) (PreH3 : (add = 0)) (PreH4 : (add = 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((q + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (q + 1 )) ”
.

Definition check_safety_wit_20 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (((k - x ) + add ) <= x)) (PreH2 : (((k - x ) + add ) >= 0)) (PreH3 : (add = 0)) (PreH4 : (add = 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((k - x ) + add ) + n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((k - x ) + add ) + n )) ”
.

Definition check_safety_wit_21 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (((k - x ) + add ) <= x)) (PreH2 : (((k - x ) + add ) >= 0)) (PreH3 : (add = 0)) (PreH4 : (add = 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_22 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (((k - x ) + add ) <= x)) (PreH2 : (add <> 0)) (PreH3 : (((k - x ) + add ) >= 1)) (PreH4 : (add <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((q + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (q + 1 )) ”
.

Definition check_safety_wit_23 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (((k - x ) + add ) <= x)) (PreH2 : (add <> 0)) (PreH3 : (((k - x ) + add ) >= 1)) (PreH4 : (add <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((k - x ) + add ) + n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((k - x ) + add ) + n )) ”
.

Definition check_safety_wit_24 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (((k - x ) + add ) <= x)) (PreH2 : (add <> 0)) (PreH3 : (((k - x ) + add ) >= 1)) (PreH4 : (add <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_25 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH8 : (add <> 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((((k - x ) + add ) + (2 * n ) ) - x ) <> (INT64_MIN)) \/ ((q + 1 ) <> (-1))) ”
  &&  “ ((q + 1 ) <> 0) ”
.

Definition check_safety_wit_26 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH8 : (add <> 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((q + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (q + 1 )) ”
.

Definition check_safety_wit_27 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH8 : (add <> 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (((((k - x ) + add ) + (2 * n ) ) - x ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((k - x ) + add ) + (2 * n ) ) - x )) ”
.

Definition check_safety_wit_28 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH8 : (add <> 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((k - x ) + add ) + (2 * n ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((k - x ) + add ) + (2 * n ) )) ”
.

Definition check_safety_wit_29 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH8 : (add <> 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((2 * n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * n )) ”
.

Definition check_safety_wit_30 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH8 : (add <> 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition check_safety_wit_31 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH8 : (add <> 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_32 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH8 : (add = 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((((k - x ) + add ) + (2 * n ) ) - x ) <> (INT64_MIN)) \/ ((q + 1 ) <> (-1))) ”
  &&  “ ((q + 1 ) <> 0) ”
.

Definition check_safety_wit_33 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH8 : (add = 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((q + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (q + 1 )) ”
.

Definition check_safety_wit_34 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH8 : (add = 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (((((k - x ) + add ) + (2 * n ) ) - x ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((k - x ) + add ) + (2 * n ) ) - x )) ”
.

Definition check_safety_wit_35 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH8 : (add = 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((k - x ) + add ) + (2 * n ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((k - x ) + add ) + (2 * n ) )) ”
.

Definition check_safety_wit_36 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH8 : (add = 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((2 * n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * n )) ”
.

Definition check_safety_wit_37 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH8 : (add = 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition check_safety_wit_38 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH8 : (add = 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_39 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (((k - x ) + add ) >= 0)) (PreH6 : (add = 0)) (PreH7 : (add = 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((((k - x ) + add ) + (2 * n ) ) - x ) <> (INT64_MIN)) \/ ((q + 1 ) <> (-1))) ”
  &&  “ ((q + 1 ) <> 0) ”
.

Definition check_safety_wit_40 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (((k - x ) + add ) >= 0)) (PreH6 : (add = 0)) (PreH7 : (add = 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((q + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (q + 1 )) ”
.

Definition check_safety_wit_41 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (((k - x ) + add ) >= 0)) (PreH6 : (add = 0)) (PreH7 : (add = 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (((((k - x ) + add ) + (2 * n ) ) - x ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((k - x ) + add ) + (2 * n ) ) - x )) ”
.

Definition check_safety_wit_42 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (((k - x ) + add ) >= 0)) (PreH6 : (add = 0)) (PreH7 : (add = 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((k - x ) + add ) + (2 * n ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((k - x ) + add ) + (2 * n ) )) ”
.

Definition check_safety_wit_43 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (((k - x ) + add ) >= 0)) (PreH6 : (add = 0)) (PreH7 : (add = 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((2 * n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * n )) ”
.

Definition check_safety_wit_44 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (((k - x ) + add ) >= 0)) (PreH6 : (add = 0)) (PreH7 : (add = 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition check_safety_wit_45 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (((k - x ) + add ) >= 0)) (PreH6 : (add = 0)) (PreH7 : (add = 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_46 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (add <> 0)) (PreH6 : (((k - x ) + add ) >= 1)) (PreH7 : (add <> 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((((k - x ) + add ) + (2 * n ) ) - x ) <> (INT64_MIN)) \/ ((q + 1 ) <> (-1))) ”
  &&  “ ((q + 1 ) <> 0) ”
.

Definition check_safety_wit_47 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (add <> 0)) (PreH6 : (((k - x ) + add ) >= 1)) (PreH7 : (add <> 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((q + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (q + 1 )) ”
.

Definition check_safety_wit_48 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (add <> 0)) (PreH6 : (((k - x ) + add ) >= 1)) (PreH7 : (add <> 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (((((k - x ) + add ) + (2 * n ) ) - x ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((k - x ) + add ) + (2 * n ) ) - x )) ”
.

Definition check_safety_wit_49 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (add <> 0)) (PreH6 : (((k - x ) + add ) >= 1)) (PreH7 : (add <> 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((k - x ) + add ) + (2 * n ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((k - x ) + add ) + (2 * n ) )) ”
.

Definition check_safety_wit_50 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (add <> 0)) (PreH6 : (((k - x ) + add ) >= 1)) (PreH7 : (add <> 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((2 * n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * n )) ”
.

Definition check_safety_wit_51 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (add <> 0)) (PreH6 : (((k - x ) + add ) >= 1)) (PreH7 : (add <> 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition check_safety_wit_52 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (add <> 0)) (PreH6 : (((k - x ) + add ) >= 1)) (PreH7 : (add <> 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_safety_wit_53 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (c: Z) (lo: Z) (hi: Z)  (PreH1 : (lo <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n ))) (PreH11 : (0 <= q)) (PreH12 : (q <= (k - 1 ))) (PreH13 : (0 <= add)) (PreH14 : (add <= 1)) (PreH15 : (c = ((k - x ) + add ))) (PreH16 : (L <= lo)) (PreH17 : (hi <= R_2)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : (CandyFeasibleInterval n x k L R_2 q add lo hi )) (PreH22 : (CandySearchBlock n x k L R_2 add old_best )),
  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "c" ) )) # Int64  |-> c)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((hi - n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (hi - n )) ”
.

Definition check_safety_wit_54 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (c: Z) (lo: Z) (hi: Z)  (PreH1 : ((hi - n ) > old_best)) (PreH2 : (lo <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (0 <= add)) (PreH15 : (add <= 1)) (PreH16 : (c = ((k - x ) + add ))) (PreH17 : (L <= lo)) (PreH18 : (hi <= R_2)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : (CandyFeasibleInterval n x k L R_2 q add lo hi )) (PreH23 : (CandySearchBlock n x k L R_2 add old_best )),
  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((( &( "c" ) )) # Int64  |-> c)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((hi - n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (hi - n )) ”
.

Definition check_entail_wit_1_1 :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (MinResult retval (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_6 )) (PreH2 : (MaxResult retval_3 retval_4 retval_5 )) (PreH3 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH5 : (MaxResult L retval_2 retval_3 )) (PreH6 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH7 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH8 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH9 : (add <> 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n ))) (PreH19 : (0 <= q)) (PreH20 : (q <= (k - 1 ))) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : (0 <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best )) (PreH27 : (q <> 0)),
  ((best) # Int64  |-> old_best)
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (((k - x ) + add ) = ((k - x ) + add )) ”
  &&  “ (L <= retval_5) ”
  &&  “ (retval_6 <= R_2) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ (CandyFeasibleInterval n x k L R_2 q add retval_5 retval_6 ) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  ((best) # Int64  |-> old_best)
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (MinResult retval (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_6 )) (PreH2 : (MaxResult retval_3 retval_4 retval_5 )) (PreH3 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH5 : (MaxResult L retval_2 retval_3 )) (PreH6 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH7 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH8 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH9 : (add <> 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n ))) (PreH19 : (0 <= q)) (PreH20 : (q <= (k - 1 ))) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : (0 <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best )) (PreH27 : (q <> 0)),
  TT && emp 
|--
  “ (CandyFeasibleInterval n x k L R_2 q add retval_5 retval_6 ) ”
  &&  “ (retval_6 <= R_2) ”
  &&  “ (L <= retval_5) ”
  &&  emp
).

Definition check_entail_wit_1_1_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (MinResult retval (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_6 )) (PreH2 : (MaxResult retval_3 retval_4 retval_5 )) (PreH3 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH5 : (MaxResult L retval_2 retval_3 )) (PreH6 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH7 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH8 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH9 : (add <> 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n ))) (PreH19 : (0 <= q)) (PreH20 : (q <= (k - 1 ))) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : (0 <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best )) (PreH27 : (q <> 0)),
  (CandyFeasibleInterval n x k L R_2 q add retval_5 retval_6 )
.

Definition check_entail_wit_1_1_split_goal_2 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (MinResult retval (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_6 )) (PreH2 : (MaxResult retval_3 retval_4 retval_5 )) (PreH3 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH5 : (MaxResult L retval_2 retval_3 )) (PreH6 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH7 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH8 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH9 : (add <> 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n ))) (PreH19 : (0 <= q)) (PreH20 : (q <= (k - 1 ))) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : (0 <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best )) (PreH27 : (q <> 0)),
  (retval_6 <= R_2)
.

Definition check_entail_wit_1_1_split_goal_3 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (MinResult retval (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_6 )) (PreH2 : (MaxResult retval_3 retval_4 retval_5 )) (PreH3 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH5 : (MaxResult L retval_2 retval_3 )) (PreH6 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH7 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH8 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH9 : (add <> 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n ))) (PreH19 : (0 <= q)) (PreH20 : (q <= (k - 1 ))) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : (0 <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best )) (PreH27 : (q <> 0)),
  (L <= retval_5)
.

Definition check_entail_wit_1_2 :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (MinResult retval (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_6 )) (PreH2 : (MaxResult retval_3 retval_4 retval_5 )) (PreH3 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH5 : (MaxResult L retval_2 retval_3 )) (PreH6 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH7 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH8 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH9 : (add = 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n ))) (PreH19 : (0 <= q)) (PreH20 : (q <= (k - 1 ))) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : (0 <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best )) (PreH27 : (q <> 0)),
  ((best) # Int64  |-> old_best)
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (((k - x ) + add ) = ((k - x ) + add )) ”
  &&  “ (L <= retval_5) ”
  &&  “ (retval_6 <= R_2) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ (CandyFeasibleInterval n x k L R_2 q add retval_5 retval_6 ) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  ((best) # Int64  |-> old_best)
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (MinResult retval (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_6 )) (PreH2 : (MaxResult retval_3 retval_4 retval_5 )) (PreH3 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH5 : (MaxResult L retval_2 retval_3 )) (PreH6 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH7 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH8 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH9 : (add = 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n ))) (PreH19 : (0 <= q)) (PreH20 : (q <= (k - 1 ))) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : (0 <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best )) (PreH27 : (q <> 0)),
  TT && emp 
|--
  “ (CandyFeasibleInterval n x k L R_2 q 0 retval_5 retval_6 ) ”
  &&  “ (retval_6 <= R_2) ”
  &&  “ (L <= retval_5) ”
  &&  emp
).

Definition check_entail_wit_1_2_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (MinResult retval (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_6 )) (PreH2 : (MaxResult retval_3 retval_4 retval_5 )) (PreH3 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH5 : (MaxResult L retval_2 retval_3 )) (PreH6 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH7 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH8 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH9 : (add = 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n ))) (PreH19 : (0 <= q)) (PreH20 : (q <= (k - 1 ))) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : (0 <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best )) (PreH27 : (q <> 0)),
  (CandyFeasibleInterval n x k L R_2 q 0 retval_5 retval_6 )
.

Definition check_entail_wit_1_2_split_goal_2 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (MinResult retval (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_6 )) (PreH2 : (MaxResult retval_3 retval_4 retval_5 )) (PreH3 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH5 : (MaxResult L retval_2 retval_3 )) (PreH6 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH7 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH8 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH9 : (add = 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n ))) (PreH19 : (0 <= q)) (PreH20 : (q <= (k - 1 ))) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : (0 <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best )) (PreH27 : (q <> 0)),
  (retval_6 <= R_2)
.

Definition check_entail_wit_1_2_split_goal_3 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (MinResult retval (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_6 )) (PreH2 : (MaxResult retval_3 retval_4 retval_5 )) (PreH3 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH5 : (MaxResult L retval_2 retval_3 )) (PreH6 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH7 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH8 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH9 : (add = 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (1 <= k)) (PreH15 : (k <= 100000000000)) (PreH16 : (n <= L)) (PreH17 : (L <= R_2)) (PreH18 : (R_2 <= (2 * n ))) (PreH19 : (0 <= q)) (PreH20 : (q <= (k - 1 ))) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : ((-1) <= old_best)) (PreH23 : (old_best <= n)) (PreH24 : (0 <= add)) (PreH25 : (add <= 1)) (PreH26 : (CandySearchBlock n x k L R_2 add old_best )) (PreH27 : (q <> 0)),
  (L <= retval_5)
.

Definition check_entail_wit_1_3 :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MinResult R_2 (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_3 )) (PreH2 : (MaxResult L retval retval_2 )) (PreH3 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH5 : (((k - x ) + add ) <= x)) (PreH6 : (((k - x ) + add ) >= 0)) (PreH7 : (add = 0)) (PreH8 : (add = 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q = 0)),
  ((best) # Int64  |-> old_best)
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (((k - x ) + add ) = ((k - x ) + add )) ”
  &&  “ (L <= retval_2) ”
  &&  “ (retval_3 <= R_2) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ (CandyFeasibleInterval n x k L R_2 q add retval_2 retval_3 ) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  ((best) # Int64  |-> old_best)
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MinResult R_2 (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_3 )) (PreH2 : (MaxResult L retval retval_2 )) (PreH3 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH5 : (((k - x ) + add ) <= x)) (PreH6 : (((k - x ) + add ) >= 0)) (PreH7 : (add = 0)) (PreH8 : (add = 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q = 0)),
  TT && emp 
|--
  “ (CandyFeasibleInterval n x k L R_2 0 0 retval_2 retval_3 ) ”
  &&  “ (retval_3 <= R_2) ”
  &&  “ (L <= retval_2) ”
  &&  emp
).

Definition check_entail_wit_1_3_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MinResult R_2 (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_3 )) (PreH2 : (MaxResult L retval retval_2 )) (PreH3 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH5 : (((k - x ) + add ) <= x)) (PreH6 : (((k - x ) + add ) >= 0)) (PreH7 : (add = 0)) (PreH8 : (add = 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q = 0)),
  (CandyFeasibleInterval n x k L R_2 0 0 retval_2 retval_3 )
.

Definition check_entail_wit_1_3_split_goal_2 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MinResult R_2 (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_3 )) (PreH2 : (MaxResult L retval retval_2 )) (PreH3 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH5 : (((k - x ) + add ) <= x)) (PreH6 : (((k - x ) + add ) >= 0)) (PreH7 : (add = 0)) (PreH8 : (add = 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q = 0)),
  (retval_3 <= R_2)
.

Definition check_entail_wit_1_3_split_goal_3 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MinResult R_2 (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_3 )) (PreH2 : (MaxResult L retval retval_2 )) (PreH3 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH5 : (((k - x ) + add ) <= x)) (PreH6 : (((k - x ) + add ) >= 0)) (PreH7 : (add = 0)) (PreH8 : (add = 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q = 0)),
  (L <= retval_2)
.

Definition check_entail_wit_1_4 :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MinResult R_2 (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_3 )) (PreH2 : (MaxResult L retval retval_2 )) (PreH3 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH5 : (((k - x ) + add ) <= x)) (PreH6 : (add <> 0)) (PreH7 : (((k - x ) + add ) >= 1)) (PreH8 : (add <> 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q = 0)),
  ((best) # Int64  |-> old_best)
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (((k - x ) + add ) = ((k - x ) + add )) ”
  &&  “ (L <= retval_2) ”
  &&  “ (retval_3 <= R_2) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ (CandyFeasibleInterval n x k L R_2 q add retval_2 retval_3 ) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  ((best) # Int64  |-> old_best)
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MinResult R_2 (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_3 )) (PreH2 : (MaxResult L retval retval_2 )) (PreH3 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH5 : (((k - x ) + add ) <= x)) (PreH6 : (add <> 0)) (PreH7 : (((k - x ) + add ) >= 1)) (PreH8 : (add <> 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q = 0)),
  TT && emp 
|--
  “ (CandyFeasibleInterval n x k L R_2 0 add retval_2 retval_3 ) ”
  &&  “ (retval_3 <= R_2) ”
  &&  “ (L <= retval_2) ”
  &&  emp
).

Definition check_entail_wit_1_4_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MinResult R_2 (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_3 )) (PreH2 : (MaxResult L retval retval_2 )) (PreH3 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH5 : (((k - x ) + add ) <= x)) (PreH6 : (add <> 0)) (PreH7 : (((k - x ) + add ) >= 1)) (PreH8 : (add <> 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q = 0)),
  (CandyFeasibleInterval n x k L R_2 0 add retval_2 retval_3 )
.

Definition check_entail_wit_1_4_split_goal_2 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MinResult R_2 (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_3 )) (PreH2 : (MaxResult L retval retval_2 )) (PreH3 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH5 : (((k - x ) + add ) <= x)) (PreH6 : (add <> 0)) (PreH7 : (((k - x ) + add ) >= 1)) (PreH8 : (add <> 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q = 0)),
  (retval_3 <= R_2)
.

Definition check_entail_wit_1_4_split_goal_3 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MinResult R_2 (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) retval_3 )) (PreH2 : (MaxResult L retval retval_2 )) (PreH3 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH4 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH5 : (((k - x ) + add ) <= x)) (PreH6 : (add <> 0)) (PreH7 : (((k - x ) + add ) >= 1)) (PreH8 : (add <> 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q = 0)),
  (L <= retval_2)
.

Definition check_return_wit_1 :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (((k - x ) + add ) < 0)) (PreH2 : (add = 0)) (PreH3 : (add = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= x)) (PreH7 : (x <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (n <= L)) (PreH11 : (L <= R_2)) (PreH12 : (R_2 <= (2 * n ))) (PreH13 : (0 <= q)) (PreH14 : (q <= (k - 1 ))) (PreH15 : (QuotientBlock k L R_2 q )) (PreH16 : ((-1) <= old_best)) (PreH17 : (old_best <= n)) (PreH18 : (0 <= add)) (PreH19 : (add <= 1)) (PreH20 : (CandySearchBlock n x k L R_2 add old_best )) (PreH21 : (q = 0)),
  ((best) # Int64  |-> old_best)
|--
  EX (new_best: Z) ,
  “ ((-1) <= new_best) ”
  &&  “ (new_best <= n) ”
  &&  “ (CandySearchBlock n x k L R_2 (add + 1 ) new_best ) ”
  &&  ((best) # Int64  |-> new_best)
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z)  (PreH1 : (((k - x ) + add ) < 0)) (PreH2 : (add = 0)) (PreH3 : (add = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= x)) (PreH7 : (x <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (n <= L)) (PreH11 : (L <= R_2)) (PreH12 : (R_2 <= (2 * n ))) (PreH13 : (0 <= q)) (PreH14 : (q <= (k - 1 ))) (PreH15 : (QuotientBlock k L R_2 q )) (PreH16 : ((-1) <= old_best)) (PreH17 : (old_best <= n)) (PreH18 : (0 <= add)) (PreH19 : (add <= 1)) (PreH20 : (CandySearchBlock n x k L R_2 add old_best )) (PreH21 : (q = 0)),
  TT && emp 
|--
  “ (CandySearchBlock n x k L R_2 (0 + 1 ) old_best ) ”
  &&  emp
).

Definition check_return_wit_1_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z)  (PreH1 : (((k - x ) + add ) < 0)) (PreH2 : (add = 0)) (PreH3 : (add = 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= x)) (PreH7 : (x <= n)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (n <= L)) (PreH11 : (L <= R_2)) (PreH12 : (R_2 <= (2 * n ))) (PreH13 : (0 <= q)) (PreH14 : (q <= (k - 1 ))) (PreH15 : (QuotientBlock k L R_2 q )) (PreH16 : ((-1) <= old_best)) (PreH17 : (old_best <= n)) (PreH18 : (0 <= add)) (PreH19 : (add <= 1)) (PreH20 : (CandySearchBlock n x k L R_2 add old_best )) (PreH21 : (q = 0)),
  (CandySearchBlock n x k L R_2 (0 + 1 ) old_best )
.

Definition check_return_wit_2 :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (((k - x ) + add ) < 1)) (PreH2 : (add <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (QuotientBlock k L R_2 q )) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : (0 <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best )) (PreH20 : (q = 0)),
  ((best) # Int64  |-> old_best)
|--
  EX (new_best: Z) ,
  “ ((-1) <= new_best) ”
  &&  “ (new_best <= n) ”
  &&  “ (CandySearchBlock n x k L R_2 (add + 1 ) new_best ) ”
  &&  ((best) # Int64  |-> new_best)
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z)  (PreH1 : (((k - x ) + add ) < 1)) (PreH2 : (add <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (QuotientBlock k L R_2 q )) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : (0 <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best )) (PreH20 : (q = 0)),
  TT && emp 
|--
  “ (CandySearchBlock n x k L R_2 (add + 1 ) old_best ) ”
  &&  emp
).

Definition check_return_wit_2_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z)  (PreH1 : (((k - x ) + add ) < 1)) (PreH2 : (add <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (QuotientBlock k L R_2 q )) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : (0 <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best )) (PreH20 : (q = 0)),
  (CandySearchBlock n x k L R_2 (add + 1 ) old_best )
.

Definition check_return_wit_3 :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (((k - x ) + add ) > x)) (PreH2 : (((k - x ) + add ) >= 0)) (PreH3 : (add = 0)) (PreH4 : (add = 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q = 0)),
  ((best) # Int64  |-> old_best)
|--
  EX (new_best: Z) ,
  “ ((-1) <= new_best) ”
  &&  “ (new_best <= n) ”
  &&  “ (CandySearchBlock n x k L R_2 (add + 1 ) new_best ) ”
  &&  ((best) # Int64  |-> new_best)
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z)  (PreH1 : (((k - x ) + add ) > x)) (PreH2 : (((k - x ) + add ) >= 0)) (PreH3 : (add = 0)) (PreH4 : (add = 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q = 0)),
  TT && emp 
|--
  “ (CandySearchBlock n x k L R_2 (0 + 1 ) old_best ) ”
  &&  emp
).

Definition check_return_wit_3_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z)  (PreH1 : (((k - x ) + add ) > x)) (PreH2 : (((k - x ) + add ) >= 0)) (PreH3 : (add = 0)) (PreH4 : (add = 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q = 0)),
  (CandySearchBlock n x k L R_2 (0 + 1 ) old_best )
.

Definition check_return_wit_4 :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (((k - x ) + add ) > x)) (PreH2 : (add <> 0)) (PreH3 : (((k - x ) + add ) >= 1)) (PreH4 : (add <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q = 0)),
  ((best) # Int64  |-> old_best)
|--
  EX (new_best: Z) ,
  “ ((-1) <= new_best) ”
  &&  “ (new_best <= n) ”
  &&  “ (CandySearchBlock n x k L R_2 (add + 1 ) new_best ) ”
  &&  ((best) # Int64  |-> new_best)
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z)  (PreH1 : (((k - x ) + add ) > x)) (PreH2 : (add <> 0)) (PreH3 : (((k - x ) + add ) >= 1)) (PreH4 : (add <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q = 0)),
  TT && emp 
|--
  “ (CandySearchBlock n x k L R_2 (add + 1 ) old_best ) ”
  &&  emp
).

Definition check_return_wit_4_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z)  (PreH1 : (((k - x ) + add ) > x)) (PreH2 : (add <> 0)) (PreH3 : (((k - x ) + add ) >= 1)) (PreH4 : (add <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q = 0)),
  (CandySearchBlock n x k L R_2 (add + 1 ) old_best )
.

Definition check_return_wit_5 :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (c: Z) (lo: Z) (hi: Z)  (PreH1 : ((hi - n ) > old_best)) (PreH2 : (lo <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (0 <= add)) (PreH15 : (add <= 1)) (PreH16 : (c = ((k - x ) + add ))) (PreH17 : (L <= lo)) (PreH18 : (hi <= R_2)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : (CandyFeasibleInterval n x k L R_2 q add lo hi )) (PreH23 : (CandySearchBlock n x k L R_2 add old_best )),
  ((best) # Int64  |-> (hi - n ))
|--
  EX (new_best: Z) ,
  “ ((-1) <= new_best) ”
  &&  “ (new_best <= n) ”
  &&  “ (CandySearchBlock n x k L R_2 (add + 1 ) new_best ) ”
  &&  ((best) # Int64  |-> new_best)
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (c: Z) (lo: Z) (hi: Z)  (PreH1 : ((hi - n ) > old_best)) (PreH2 : (lo <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (0 <= add)) (PreH15 : (add <= 1)) (PreH16 : (c = ((k - x ) + add ))) (PreH17 : (L <= lo)) (PreH18 : (hi <= R_2)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : (CandyFeasibleInterval n x k L R_2 q add lo hi )) (PreH23 : (CandySearchBlock n x k L R_2 add old_best )),
  TT && emp 
|--
  “ (CandySearchBlock n x k L R_2 (add + 1 ) (hi - n ) ) ”
  &&  emp
).

Definition check_return_wit_5_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (c: Z) (lo: Z) (hi: Z)  (PreH1 : ((hi - n ) > old_best)) (PreH2 : (lo <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (0 <= add)) (PreH15 : (add <= 1)) (PreH16 : (c = ((k - x ) + add ))) (PreH17 : (L <= lo)) (PreH18 : (hi <= R_2)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : (CandyFeasibleInterval n x k L R_2 q add lo hi )) (PreH23 : (CandySearchBlock n x k L R_2 add old_best )),
  (CandySearchBlock n x k L R_2 (add + 1 ) (hi - n ) )
.

Definition check_return_wit_6 :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (c: Z) (lo: Z) (hi: Z)  (PreH1 : (lo > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n ))) (PreH11 : (0 <= q)) (PreH12 : (q <= (k - 1 ))) (PreH13 : (0 <= add)) (PreH14 : (add <= 1)) (PreH15 : (c = ((k - x ) + add ))) (PreH16 : (L <= lo)) (PreH17 : (hi <= R_2)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : (CandyFeasibleInterval n x k L R_2 q add lo hi )) (PreH22 : (CandySearchBlock n x k L R_2 add old_best )),
  ((best) # Int64  |-> old_best)
|--
  EX (new_best: Z) ,
  “ ((-1) <= new_best) ”
  &&  “ (new_best <= n) ”
  &&  “ (CandySearchBlock n x k L R_2 (add + 1 ) new_best ) ”
  &&  ((best) # Int64  |-> new_best)
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (c: Z) (lo: Z) (hi: Z)  (PreH1 : (lo > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n ))) (PreH11 : (0 <= q)) (PreH12 : (q <= (k - 1 ))) (PreH13 : (0 <= add)) (PreH14 : (add <= 1)) (PreH15 : (c = ((k - x ) + add ))) (PreH16 : (L <= lo)) (PreH17 : (hi <= R_2)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : (CandyFeasibleInterval n x k L R_2 q add lo hi )) (PreH22 : (CandySearchBlock n x k L R_2 add old_best )),
  TT && emp 
|--
  “ (CandySearchBlock n x k L R_2 (add + 1 ) old_best ) ”
  &&  emp
).

Definition check_return_wit_6_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (c: Z) (lo: Z) (hi: Z)  (PreH1 : (lo > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n ))) (PreH11 : (0 <= q)) (PreH12 : (q <= (k - 1 ))) (PreH13 : (0 <= add)) (PreH14 : (add <= 1)) (PreH15 : (c = ((k - x ) + add ))) (PreH16 : (L <= lo)) (PreH17 : (hi <= R_2)) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : (CandyFeasibleInterval n x k L R_2 q add lo hi )) (PreH22 : (CandySearchBlock n x k L R_2 add old_best )),
  (CandySearchBlock n x k L R_2 (add + 1 ) old_best )
.

Definition check_return_wit_7 :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (c: Z) (lo: Z) (hi: Z)  (PreH1 : ((hi - n ) <= old_best)) (PreH2 : (lo <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (0 <= add)) (PreH15 : (add <= 1)) (PreH16 : (c = ((k - x ) + add ))) (PreH17 : (L <= lo)) (PreH18 : (hi <= R_2)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : (CandyFeasibleInterval n x k L R_2 q add lo hi )) (PreH23 : (CandySearchBlock n x k L R_2 add old_best )),
  ((best) # Int64  |-> old_best)
|--
  EX (new_best: Z) ,
  “ ((-1) <= new_best) ”
  &&  “ (new_best <= n) ”
  &&  “ (CandySearchBlock n x k L R_2 (add + 1 ) new_best ) ”
  &&  ((best) # Int64  |-> new_best)
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (c: Z) (lo: Z) (hi: Z)  (PreH1 : ((hi - n ) <= old_best)) (PreH2 : (lo <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (0 <= add)) (PreH15 : (add <= 1)) (PreH16 : (c = ((k - x ) + add ))) (PreH17 : (L <= lo)) (PreH18 : (hi <= R_2)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : (CandyFeasibleInterval n x k L R_2 q add lo hi )) (PreH23 : (CandySearchBlock n x k L R_2 add old_best )),
  TT && emp 
|--
  “ (CandySearchBlock n x k L R_2 (add + 1 ) old_best ) ”
  &&  emp
).

Definition check_return_wit_7_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (c: Z) (lo: Z) (hi: Z)  (PreH1 : ((hi - n ) <= old_best)) (PreH2 : (lo <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (0 <= add)) (PreH15 : (add <= 1)) (PreH16 : (c = ((k - x ) + add ))) (PreH17 : (L <= lo)) (PreH18 : (hi <= R_2)) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (QuotientBlock k L R_2 q )) (PreH22 : (CandyFeasibleInterval n x k L R_2 q add lo hi )) (PreH23 : (CandySearchBlock n x k L R_2 add old_best )),
  (CandySearchBlock n x k L R_2 (add + 1 ) old_best )
.

Definition check_partial_solve_wit_1_pure :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (add <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n ))) (PreH11 : (0 <= q)) (PreH12 : (q <= (k - 1 ))) (PreH13 : (QuotientBlock k L R_2 q )) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : (0 <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best )) (PreH19 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (((((k - x ) + add ) - 1 ) ÷ q ) <= 1000000000000) ”
  &&  “ ((-1000000000000) <= ((((k - x ) + add ) - 1 ) ÷ q )) ”
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (((k - x ) + add ) <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (R_2 <= INT64_MAX)) (PreH10 : (old_best >= INT64_MIN)) (PreH11 : (add >= INT64_MIN)) (PreH12 : (k >= INT64_MIN)) (PreH13 : (x >= INT64_MIN)) (PreH14 : (n >= INT64_MIN)) (PreH15 : (q >= INT64_MIN)) (PreH16 : (((k - x ) + add ) >= INT64_MIN)) (PreH17 : (L >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (add <> 0)) (PreH20 : (1 <= n)) (PreH21 : (n <= 100000000000)) (PreH22 : (1 <= x)) (PreH23 : (x <= n)) (PreH24 : (1 <= k)) (PreH25 : (k <= 100000000000)) (PreH26 : (n <= L)) (PreH27 : (L <= R_2)) (PreH28 : (R_2 <= (2 * n ))) (PreH29 : (0 <= q)) (PreH30 : (q <= (k - 1 ))) (PreH31 : (QuotientBlock k L R_2 q )) (PreH32 : ((-1) <= old_best)) (PreH33 : (old_best <= n)) (PreH34 : (0 <= add)) (PreH35 : (add <= 1)) (PreH36 : (CandySearchBlock n x k L R_2 add old_best )) (PreH37 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= ((((k - x ) + add ) - 1 ) ÷ q )) ”
  &&  “ (((((k - x ) + add ) - 1 ) ÷ q ) <= 1000000000000) ”
).

Definition check_partial_solve_wit_1_pure_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (((k - x ) + add ) <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (R_2 <= INT64_MAX)) (PreH10 : (old_best >= INT64_MIN)) (PreH11 : (add >= INT64_MIN)) (PreH12 : (k >= INT64_MIN)) (PreH13 : (x >= INT64_MIN)) (PreH14 : (n >= INT64_MIN)) (PreH15 : (q >= INT64_MIN)) (PreH16 : (((k - x ) + add ) >= INT64_MIN)) (PreH17 : (L >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (add <> 0)) (PreH20 : (1 <= n)) (PreH21 : (n <= 100000000000)) (PreH22 : (1 <= x)) (PreH23 : (x <= n)) (PreH24 : (1 <= k)) (PreH25 : (k <= 100000000000)) (PreH26 : (n <= L)) (PreH27 : (L <= R_2)) (PreH28 : (R_2 <= (2 * n ))) (PreH29 : (0 <= q)) (PreH30 : (q <= (k - 1 ))) (PreH31 : (QuotientBlock k L R_2 q )) (PreH32 : ((-1) <= old_best)) (PreH33 : (old_best <= n)) (PreH34 : (0 <= add)) (PreH35 : (add <= 1)) (PreH36 : (CandySearchBlock n x k L R_2 add old_best )) (PreH37 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= ((((k - x ) + add ) - 1 ) ÷ q )) ”
.

Definition check_partial_solve_wit_1_pure_split_goal_2 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (((k - x ) + add ) <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (R_2 <= INT64_MAX)) (PreH10 : (old_best >= INT64_MIN)) (PreH11 : (add >= INT64_MIN)) (PreH12 : (k >= INT64_MIN)) (PreH13 : (x >= INT64_MIN)) (PreH14 : (n >= INT64_MIN)) (PreH15 : (q >= INT64_MIN)) (PreH16 : (((k - x ) + add ) >= INT64_MIN)) (PreH17 : (L >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (add <> 0)) (PreH20 : (1 <= n)) (PreH21 : (n <= 100000000000)) (PreH22 : (1 <= x)) (PreH23 : (x <= n)) (PreH24 : (1 <= k)) (PreH25 : (k <= 100000000000)) (PreH26 : (n <= L)) (PreH27 : (L <= R_2)) (PreH28 : (R_2 <= (2 * n ))) (PreH29 : (0 <= q)) (PreH30 : (q <= (k - 1 ))) (PreH31 : (QuotientBlock k L R_2 q )) (PreH32 : ((-1) <= old_best)) (PreH33 : (old_best <= n)) (PreH34 : (0 <= add)) (PreH35 : (add <= 1)) (PreH36 : (CandySearchBlock n x k L R_2 add old_best )) (PreH37 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (((((k - x ) + add ) - 1 ) ÷ q ) <= 1000000000000) ”
.

Definition check_partial_solve_wit_1_aux :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (add <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n ))) (PreH11 : (0 <= q)) (PreH12 : (q <= (k - 1 ))) (PreH13 : (QuotientBlock k L R_2 q )) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : (0 <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best )) (PreH19 : (q <> 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= R_2) ”
  &&  “ (R_2 <= 1000000000000) ”
  &&  “ ((-1000000000000) <= ((((k - x ) + add ) - 1 ) ÷ q )) ”
  &&  “ (((((k - x ) + add ) - 1 ) ÷ q ) <= 1000000000000) ”
  &&  “ (add <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q <> 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_1 := check_partial_solve_wit_1_pure -> check_partial_solve_wit_1_aux.

Definition check_partial_solve_wit_2_pure :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (add = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n ))) (PreH11 : (0 <= q)) (PreH12 : (q <= (k - 1 ))) (PreH13 : (QuotientBlock k L R_2 q )) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : (0 <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best )) (PreH19 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((k - x ) + 0 ) ÷ q ) <= 1000000000000) ”
  &&  “ ((-1000000000000) <= (((k - x ) + 0 ) ÷ q )) ”
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (((k - x ) + add ) <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (R_2 <= INT64_MAX)) (PreH10 : (old_best >= INT64_MIN)) (PreH11 : (add >= INT64_MIN)) (PreH12 : (k >= INT64_MIN)) (PreH13 : (x >= INT64_MIN)) (PreH14 : (n >= INT64_MIN)) (PreH15 : (q >= INT64_MIN)) (PreH16 : (((k - x ) + add ) >= INT64_MIN)) (PreH17 : (L >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (add = 0)) (PreH20 : (1 <= n)) (PreH21 : (n <= 100000000000)) (PreH22 : (1 <= x)) (PreH23 : (x <= n)) (PreH24 : (1 <= k)) (PreH25 : (k <= 100000000000)) (PreH26 : (n <= L)) (PreH27 : (L <= R_2)) (PreH28 : (R_2 <= (2 * n ))) (PreH29 : (0 <= q)) (PreH30 : (q <= (k - 1 ))) (PreH31 : (QuotientBlock k L R_2 q )) (PreH32 : ((-1) <= old_best)) (PreH33 : (old_best <= n)) (PreH34 : (0 <= add)) (PreH35 : (add <= 1)) (PreH36 : (CandySearchBlock n x k L R_2 add old_best )) (PreH37 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= (((k - x ) + 0 ) ÷ q )) ”
  &&  “ ((((k - x ) + 0 ) ÷ q ) <= 1000000000000) ”
).

Definition check_partial_solve_wit_2_pure_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (((k - x ) + add ) <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (R_2 <= INT64_MAX)) (PreH10 : (old_best >= INT64_MIN)) (PreH11 : (add >= INT64_MIN)) (PreH12 : (k >= INT64_MIN)) (PreH13 : (x >= INT64_MIN)) (PreH14 : (n >= INT64_MIN)) (PreH15 : (q >= INT64_MIN)) (PreH16 : (((k - x ) + add ) >= INT64_MIN)) (PreH17 : (L >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (add = 0)) (PreH20 : (1 <= n)) (PreH21 : (n <= 100000000000)) (PreH22 : (1 <= x)) (PreH23 : (x <= n)) (PreH24 : (1 <= k)) (PreH25 : (k <= 100000000000)) (PreH26 : (n <= L)) (PreH27 : (L <= R_2)) (PreH28 : (R_2 <= (2 * n ))) (PreH29 : (0 <= q)) (PreH30 : (q <= (k - 1 ))) (PreH31 : (QuotientBlock k L R_2 q )) (PreH32 : ((-1) <= old_best)) (PreH33 : (old_best <= n)) (PreH34 : (0 <= add)) (PreH35 : (add <= 1)) (PreH36 : (CandySearchBlock n x k L R_2 add old_best )) (PreH37 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= (((k - x ) + 0 ) ÷ q )) ”
.

Definition check_partial_solve_wit_2_pure_split_goal_2 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (((k - x ) + add ) <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (R_2 <= INT64_MAX)) (PreH10 : (old_best >= INT64_MIN)) (PreH11 : (add >= INT64_MIN)) (PreH12 : (k >= INT64_MIN)) (PreH13 : (x >= INT64_MIN)) (PreH14 : (n >= INT64_MIN)) (PreH15 : (q >= INT64_MIN)) (PreH16 : (((k - x ) + add ) >= INT64_MIN)) (PreH17 : (L >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (add = 0)) (PreH20 : (1 <= n)) (PreH21 : (n <= 100000000000)) (PreH22 : (1 <= x)) (PreH23 : (x <= n)) (PreH24 : (1 <= k)) (PreH25 : (k <= 100000000000)) (PreH26 : (n <= L)) (PreH27 : (L <= R_2)) (PreH28 : (R_2 <= (2 * n ))) (PreH29 : (0 <= q)) (PreH30 : (q <= (k - 1 ))) (PreH31 : (QuotientBlock k L R_2 q )) (PreH32 : ((-1) <= old_best)) (PreH33 : (old_best <= n)) (PreH34 : (0 <= add)) (PreH35 : (add <= 1)) (PreH36 : (CandySearchBlock n x k L R_2 add old_best )) (PreH37 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> L)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((k - x ) + 0 ) ÷ q ) <= 1000000000000) ”
.

Definition check_partial_solve_wit_2_aux :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (add = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000000000)) (PreH4 : (1 <= x)) (PreH5 : (x <= n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (n <= L)) (PreH9 : (L <= R_2)) (PreH10 : (R_2 <= (2 * n ))) (PreH11 : (0 <= q)) (PreH12 : (q <= (k - 1 ))) (PreH13 : (QuotientBlock k L R_2 q )) (PreH14 : ((-1) <= old_best)) (PreH15 : (old_best <= n)) (PreH16 : (0 <= add)) (PreH17 : (add <= 1)) (PreH18 : (CandySearchBlock n x k L R_2 add old_best )) (PreH19 : (q <> 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= R_2) ”
  &&  “ (R_2 <= 1000000000000) ”
  &&  “ ((-1000000000000) <= (((k - x ) + add ) ÷ q )) ”
  &&  “ ((((k - x ) + add ) ÷ q ) <= 1000000000000) ”
  &&  “ (add = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q <> 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_2 := check_partial_solve_wit_2_pure -> check_partial_solve_wit_2_aux.

Definition check_partial_solve_wit_3 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z)  (PreH1 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH2 : (add <> 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (QuotientBlock k L R_2 q )) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : (0 <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best )) (PreH20 : (q <> 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= (((k - x ) + add ) - x )) ”
  &&  “ ((((k - x ) + add ) - x ) <= 1000000000000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 1000000000000) ”
  &&  “ (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval ) ”
  &&  “ (add <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q <> 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_4 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH2 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH3 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH4 : (add <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q <> 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= L) ”
  &&  “ (L <= 1000000000000) ”
  &&  “ ((-1000000000000) <= retval_2) ”
  &&  “ (retval_2 <= 1000000000000) ”
  &&  “ (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x )) ”
  &&  “ ((((k - x ) + add ) - x ) <= (retval_2 * q )) ”
  &&  “ (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval ) ”
  &&  “ (add <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q <> 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_5 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z)  (PreH1 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH2 : (add = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= x)) (PreH6 : (x <= n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (n <= L)) (PreH10 : (L <= R_2)) (PreH11 : (R_2 <= (2 * n ))) (PreH12 : (0 <= q)) (PreH13 : (q <= (k - 1 ))) (PreH14 : (QuotientBlock k L R_2 q )) (PreH15 : ((-1) <= old_best)) (PreH16 : (old_best <= n)) (PreH17 : (0 <= add)) (PreH18 : (add <= 1)) (PreH19 : (CandySearchBlock n x k L R_2 add old_best )) (PreH20 : (q <> 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= (((k - x ) + add ) - x )) ”
  &&  “ ((((k - x ) + add ) - x ) <= 1000000000000) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= 1000000000000) ”
  &&  “ (MinResult R_2 (((k - x ) + add ) ÷ q ) retval ) ”
  &&  “ (add = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q <> 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_6 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH2 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH3 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH4 : (add = 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q <> 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= L) ”
  &&  “ (L <= 1000000000000) ”
  &&  “ ((-1000000000000) <= retval_2) ”
  &&  “ (retval_2 <= 1000000000000) ”
  &&  “ (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x )) ”
  &&  “ ((((k - x ) + add ) - x ) <= (retval_2 * q )) ”
  &&  “ (MinResult R_2 (((k - x ) + add ) ÷ q ) retval ) ”
  &&  “ (add = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q <> 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_7 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MaxResult L retval_2 retval_3 )) (PreH2 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH3 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH4 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH5 : (add <> 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n ))) (PreH15 : (0 <= q)) (PreH16 : (q <= (k - 1 ))) (PreH17 : (QuotientBlock k L R_2 q )) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (0 <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best )) (PreH23 : (q <> 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= (((k - x ) + add ) + n )) ”
  &&  “ ((((k - x ) + add ) + n ) <= 1000000000000) ”
  &&  “ (1 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= 1000000000000) ”
  &&  “ (MaxResult L retval_2 retval_3 ) ”
  &&  “ (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x )) ”
  &&  “ ((((k - x ) + add ) - x ) <= (retval_2 * q )) ”
  &&  “ (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval ) ”
  &&  “ (add <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q <> 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_8_pure :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH2 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH3 : (MaxResult L retval_2 retval_3 )) (PreH4 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH5 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH6 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH7 : (add <> 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_3)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (retval_3 <= 1000000000000) ”
  &&  “ ((-1000000000000) <= retval_3) ”
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_3 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_3 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH24 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH25 : (MaxResult L retval_2 retval_3 )) (PreH26 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH27 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH28 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH29 : (add <> 0)) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000000000)) (PreH32 : (1 <= x)) (PreH33 : (x <= n)) (PreH34 : (1 <= k)) (PreH35 : (k <= 100000000000)) (PreH36 : (n <= L)) (PreH37 : (L <= R_2)) (PreH38 : (R_2 <= (2 * n ))) (PreH39 : (0 <= q)) (PreH40 : (q <= (k - 1 ))) (PreH41 : (QuotientBlock k L R_2 q )) (PreH42 : ((-1) <= old_best)) (PreH43 : (old_best <= n)) (PreH44 : (0 <= add)) (PreH45 : (add <= 1)) (PreH46 : (CandySearchBlock n x k L R_2 add old_best )) (PreH47 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_3)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= retval_3) ”
  &&  “ (retval_3 <= 1000000000000) ”
).

Definition check_partial_solve_wit_8_pure_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_3 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_3 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH24 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH25 : (MaxResult L retval_2 retval_3 )) (PreH26 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH27 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH28 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH29 : (add <> 0)) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000000000)) (PreH32 : (1 <= x)) (PreH33 : (x <= n)) (PreH34 : (1 <= k)) (PreH35 : (k <= 100000000000)) (PreH36 : (n <= L)) (PreH37 : (L <= R_2)) (PreH38 : (R_2 <= (2 * n ))) (PreH39 : (0 <= q)) (PreH40 : (q <= (k - 1 ))) (PreH41 : (QuotientBlock k L R_2 q )) (PreH42 : ((-1) <= old_best)) (PreH43 : (old_best <= n)) (PreH44 : (0 <= add)) (PreH45 : (add <= 1)) (PreH46 : (CandySearchBlock n x k L R_2 add old_best )) (PreH47 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_3)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= retval_3) ”
.

Definition check_partial_solve_wit_8_pure_split_goal_2 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_3 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_3 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH24 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH25 : (MaxResult L retval_2 retval_3 )) (PreH26 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH27 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH28 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH29 : (add <> 0)) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000000000)) (PreH32 : (1 <= x)) (PreH33 : (x <= n)) (PreH34 : (1 <= k)) (PreH35 : (k <= 100000000000)) (PreH36 : (n <= L)) (PreH37 : (L <= R_2)) (PreH38 : (R_2 <= (2 * n ))) (PreH39 : (0 <= q)) (PreH40 : (q <= (k - 1 ))) (PreH41 : (QuotientBlock k L R_2 q )) (PreH42 : ((-1) <= old_best)) (PreH43 : (old_best <= n)) (PreH44 : (0 <= add)) (PreH45 : (add <= 1)) (PreH46 : (CandySearchBlock n x k L R_2 add old_best )) (PreH47 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_3)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (retval_3 <= 1000000000000) ”
.

Definition check_partial_solve_wit_8_aux :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH2 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH3 : (MaxResult L retval_2 retval_3 )) (PreH4 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH5 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH6 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH7 : (add <> 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q <> 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= retval_3) ”
  &&  “ (retval_3 <= 1000000000000) ”
  &&  “ ((-1000000000000) <= retval_4) ”
  &&  “ (retval_4 <= 1000000000000) ”
  &&  “ (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n )) ”
  &&  “ ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) )) ”
  &&  “ (MaxResult L retval_2 retval_3 ) ”
  &&  “ (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x )) ”
  &&  “ ((((k - x ) + add ) - x ) <= (retval_2 * q )) ”
  &&  “ (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval ) ”
  &&  “ (add <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q <> 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_8 := check_partial_solve_wit_8_pure -> check_partial_solve_wit_8_aux.

Definition check_partial_solve_wit_9 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (MaxResult L retval_2 retval_3 )) (PreH2 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH3 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH4 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH5 : (add = 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= x)) (PreH9 : (x <= n)) (PreH10 : (1 <= k)) (PreH11 : (k <= 100000000000)) (PreH12 : (n <= L)) (PreH13 : (L <= R_2)) (PreH14 : (R_2 <= (2 * n ))) (PreH15 : (0 <= q)) (PreH16 : (q <= (k - 1 ))) (PreH17 : (QuotientBlock k L R_2 q )) (PreH18 : ((-1) <= old_best)) (PreH19 : (old_best <= n)) (PreH20 : (0 <= add)) (PreH21 : (add <= 1)) (PreH22 : (CandySearchBlock n x k L R_2 add old_best )) (PreH23 : (q <> 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= (((k - x ) + add ) + n )) ”
  &&  “ ((((k - x ) + add ) + n ) <= 1000000000000) ”
  &&  “ (1 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= 1000000000000) ”
  &&  “ (MaxResult L retval_2 retval_3 ) ”
  &&  “ (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x )) ”
  &&  “ ((((k - x ) + add ) - x ) <= (retval_2 * q )) ”
  &&  “ (MinResult R_2 (((k - x ) + add ) ÷ q ) retval ) ”
  &&  “ (add = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q <> 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_10_pure :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH2 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH3 : (MaxResult L retval_2 retval_3 )) (PreH4 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH5 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH6 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH7 : (add = 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_3)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (retval_3 <= 1000000000000) ”
  &&  “ ((-1000000000000) <= retval_3) ”
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_3 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_3 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH24 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH25 : (MaxResult L retval_2 retval_3 )) (PreH26 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH27 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH28 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH29 : (add = 0)) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000000000)) (PreH32 : (1 <= x)) (PreH33 : (x <= n)) (PreH34 : (1 <= k)) (PreH35 : (k <= 100000000000)) (PreH36 : (n <= L)) (PreH37 : (L <= R_2)) (PreH38 : (R_2 <= (2 * n ))) (PreH39 : (0 <= q)) (PreH40 : (q <= (k - 1 ))) (PreH41 : (QuotientBlock k L R_2 q )) (PreH42 : ((-1) <= old_best)) (PreH43 : (old_best <= n)) (PreH44 : (0 <= add)) (PreH45 : (add <= 1)) (PreH46 : (CandySearchBlock n x k L R_2 add old_best )) (PreH47 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_3)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= retval_3) ”
  &&  “ (retval_3 <= 1000000000000) ”
).

Definition check_partial_solve_wit_10_pure_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_3 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_3 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH24 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH25 : (MaxResult L retval_2 retval_3 )) (PreH26 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH27 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH28 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH29 : (add = 0)) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000000000)) (PreH32 : (1 <= x)) (PreH33 : (x <= n)) (PreH34 : (1 <= k)) (PreH35 : (k <= 100000000000)) (PreH36 : (n <= L)) (PreH37 : (L <= R_2)) (PreH38 : (R_2 <= (2 * n ))) (PreH39 : (0 <= q)) (PreH40 : (q <= (k - 1 ))) (PreH41 : (QuotientBlock k L R_2 q )) (PreH42 : ((-1) <= old_best)) (PreH43 : (old_best <= n)) (PreH44 : (0 <= add)) (PreH45 : (add <= 1)) (PreH46 : (CandySearchBlock n x k L R_2 add old_best )) (PreH47 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_3)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= retval_3) ”
.

Definition check_partial_solve_wit_10_pure_split_goal_2 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_3 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_3 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH24 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH25 : (MaxResult L retval_2 retval_3 )) (PreH26 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH27 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH28 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH29 : (add = 0)) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000000000)) (PreH32 : (1 <= x)) (PreH33 : (x <= n)) (PreH34 : (1 <= k)) (PreH35 : (k <= 100000000000)) (PreH36 : (n <= L)) (PreH37 : (L <= R_2)) (PreH38 : (R_2 <= (2 * n ))) (PreH39 : (0 <= q)) (PreH40 : (q <= (k - 1 ))) (PreH41 : (QuotientBlock k L R_2 q )) (PreH42 : ((-1) <= old_best)) (PreH43 : (old_best <= n)) (PreH44 : (0 <= add)) (PreH45 : (add <= 1)) (PreH46 : (CandySearchBlock n x k L R_2 add old_best )) (PreH47 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_3)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (retval_3 <= 1000000000000) ”
.

Definition check_partial_solve_wit_10_aux :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH2 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH3 : (MaxResult L retval_2 retval_3 )) (PreH4 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH5 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH6 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH7 : (add = 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q <> 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= retval_3) ”
  &&  “ (retval_3 <= 1000000000000) ”
  &&  “ ((-1000000000000) <= retval_4) ”
  &&  “ (retval_4 <= 1000000000000) ”
  &&  “ (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n )) ”
  &&  “ ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) )) ”
  &&  “ (MaxResult L retval_2 retval_3 ) ”
  &&  “ (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x )) ”
  &&  “ ((((k - x ) + add ) - x ) <= (retval_2 * q )) ”
  &&  “ (MinResult R_2 (((k - x ) + add ) ÷ q ) retval ) ”
  &&  “ (add = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q <> 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_10 := check_partial_solve_wit_10_pure -> check_partial_solve_wit_10_aux.

Definition check_partial_solve_wit_11 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (((k - x ) + add ) <= x)) (PreH2 : (((k - x ) + add ) >= 0)) (PreH3 : (add = 0)) (PreH4 : (add = 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q = 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= (((k - x ) + add ) + n )) ”
  &&  “ ((((k - x ) + add ) + n ) <= 1000000000000) ”
  &&  “ (1 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= 1000000000000) ”
  &&  “ (((k - x ) + add ) <= x) ”
  &&  “ (((k - x ) + add ) >= 0) ”
  &&  “ (add = 0) ”
  &&  “ (add = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q = 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_12 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z)  (PreH1 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH2 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH3 : (((k - x ) + add ) <= x)) (PreH4 : (((k - x ) + add ) >= 0)) (PreH5 : (add = 0)) (PreH6 : (add = 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000000000)) (PreH9 : (1 <= x)) (PreH10 : (x <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 100000000000)) (PreH13 : (n <= L)) (PreH14 : (L <= R_2)) (PreH15 : (R_2 <= (2 * n ))) (PreH16 : (0 <= q)) (PreH17 : (q <= (k - 1 ))) (PreH18 : (QuotientBlock k L R_2 q )) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (0 <= add)) (PreH22 : (add <= 1)) (PreH23 : (CandySearchBlock n x k L R_2 add old_best )) (PreH24 : (q = 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= L) ”
  &&  “ (L <= 1000000000000) ”
  &&  “ ((-1000000000000) <= retval) ”
  &&  “ (retval <= 1000000000000) ”
  &&  “ (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n )) ”
  &&  “ ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) )) ”
  &&  “ (((k - x ) + add ) <= x) ”
  &&  “ (((k - x ) + add ) >= 0) ”
  &&  “ (add = 0) ”
  &&  “ (add = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q = 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_13 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z)  (PreH1 : (((k - x ) + add ) <= x)) (PreH2 : (add <> 0)) (PreH3 : (((k - x ) + add ) >= 1)) (PreH4 : (add <> 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= x)) (PreH8 : (x <= n)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (n <= L)) (PreH12 : (L <= R_2)) (PreH13 : (R_2 <= (2 * n ))) (PreH14 : (0 <= q)) (PreH15 : (q <= (k - 1 ))) (PreH16 : (QuotientBlock k L R_2 q )) (PreH17 : ((-1) <= old_best)) (PreH18 : (old_best <= n)) (PreH19 : (0 <= add)) (PreH20 : (add <= 1)) (PreH21 : (CandySearchBlock n x k L R_2 add old_best )) (PreH22 : (q = 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= (((k - x ) + add ) + n )) ”
  &&  “ ((((k - x ) + add ) + n ) <= 1000000000000) ”
  &&  “ (1 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= 1000000000000) ”
  &&  “ (((k - x ) + add ) <= x) ”
  &&  “ (add <> 0) ”
  &&  “ (((k - x ) + add ) >= 1) ”
  &&  “ (add <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q = 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_14 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z)  (PreH1 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH2 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH3 : (((k - x ) + add ) <= x)) (PreH4 : (add <> 0)) (PreH5 : (((k - x ) + add ) >= 1)) (PreH6 : (add <> 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000000000)) (PreH9 : (1 <= x)) (PreH10 : (x <= n)) (PreH11 : (1 <= k)) (PreH12 : (k <= 100000000000)) (PreH13 : (n <= L)) (PreH14 : (L <= R_2)) (PreH15 : (R_2 <= (2 * n ))) (PreH16 : (0 <= q)) (PreH17 : (q <= (k - 1 ))) (PreH18 : (QuotientBlock k L R_2 q )) (PreH19 : ((-1) <= old_best)) (PreH20 : (old_best <= n)) (PreH21 : (0 <= add)) (PreH22 : (add <= 1)) (PreH23 : (CandySearchBlock n x k L R_2 add old_best )) (PreH24 : (q = 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= L) ”
  &&  “ (L <= 1000000000000) ”
  &&  “ ((-1000000000000) <= retval) ”
  &&  “ (retval <= 1000000000000) ”
  &&  “ (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n )) ”
  &&  “ ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) )) ”
  &&  “ (((k - x ) + add ) <= x) ”
  &&  “ (add <> 0) ”
  &&  “ (((k - x ) + add ) >= 1) ”
  &&  “ (add <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q = 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_15_pure :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH8 : (add <> 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) <= 1000000000000) ”
  &&  “ ((-1000000000000) <= (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) )) ”
  &&  “ (retval <= 1000000000000) ”
  &&  “ ((-1000000000000) <= retval) ”
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_5 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_5 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (MaxResult retval_3 retval_4 retval_5 )) (PreH24 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH25 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH26 : (MaxResult L retval_2 retval_3 )) (PreH27 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH28 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH29 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH30 : (add <> 0)) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n ))) (PreH40 : (0 <= q)) (PreH41 : (q <= (k - 1 ))) (PreH42 : (QuotientBlock k L R_2 q )) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : (0 <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best )) (PreH48 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= retval) ”
  &&  “ (retval <= 1000000000000) ”
  &&  “ ((-1000000000000) <= (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) )) ”
  &&  “ ((((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) <= 1000000000000) ”
).

Definition check_partial_solve_wit_15_pure_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_5 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_5 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (MaxResult retval_3 retval_4 retval_5 )) (PreH24 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH25 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH26 : (MaxResult L retval_2 retval_3 )) (PreH27 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH28 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH29 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH30 : (add <> 0)) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n ))) (PreH40 : (0 <= q)) (PreH41 : (q <= (k - 1 ))) (PreH42 : (QuotientBlock k L R_2 q )) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : (0 <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best )) (PreH48 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= retval) ”
.

Definition check_partial_solve_wit_15_pure_split_goal_2 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_5 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_5 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (MaxResult retval_3 retval_4 retval_5 )) (PreH24 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH25 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH26 : (MaxResult L retval_2 retval_3 )) (PreH27 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH28 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH29 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH30 : (add <> 0)) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n ))) (PreH40 : (0 <= q)) (PreH41 : (q <= (k - 1 ))) (PreH42 : (QuotientBlock k L R_2 q )) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : (0 <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best )) (PreH48 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (retval <= 1000000000000) ”
.

Definition check_partial_solve_wit_15_pure_split_goal_3 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_5 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_5 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (MaxResult retval_3 retval_4 retval_5 )) (PreH24 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH25 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH26 : (MaxResult L retval_2 retval_3 )) (PreH27 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH28 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH29 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH30 : (add <> 0)) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n ))) (PreH40 : (0 <= q)) (PreH41 : (q <= (k - 1 ))) (PreH42 : (QuotientBlock k L R_2 q )) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : (0 <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best )) (PreH48 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) )) ”
.

Definition check_partial_solve_wit_15_pure_split_goal_4 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_5 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_5 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (MaxResult retval_3 retval_4 retval_5 )) (PreH24 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH25 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH26 : (MaxResult L retval_2 retval_3 )) (PreH27 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH28 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH29 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH30 : (add <> 0)) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n ))) (PreH40 : (0 <= q)) (PreH41 : (q <= (k - 1 ))) (PreH42 : (QuotientBlock k L R_2 q )) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : (0 <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best )) (PreH48 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) <= 1000000000000) ”
.

Definition check_partial_solve_wit_15_aux :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval )) (PreH8 : (add <> 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= retval) ”
  &&  “ (retval <= 1000000000000) ”
  &&  “ ((-1000000000000) <= (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) )) ”
  &&  “ ((((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) <= 1000000000000) ”
  &&  “ (MaxResult retval_3 retval_4 retval_5 ) ”
  &&  “ (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n )) ”
  &&  “ ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) )) ”
  &&  “ (MaxResult L retval_2 retval_3 ) ”
  &&  “ (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x )) ”
  &&  “ ((((k - x ) + add ) - x ) <= (retval_2 * q )) ”
  &&  “ (MinResult R_2 ((((k - x ) + add ) - 1 ) ÷ q ) retval ) ”
  &&  “ (add <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q <> 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_15 := check_partial_solve_wit_15_pure -> check_partial_solve_wit_15_aux.

Definition check_partial_solve_wit_16_pure :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH8 : (add = 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((((k - x ) + 0 ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) <= 1000000000000) ”
  &&  “ ((-1000000000000) <= (((((k - x ) + 0 ) + (2 * n ) ) - x ) ÷ (q + 1 ) )) ”
  &&  “ (retval <= 1000000000000) ”
  &&  “ ((-1000000000000) <= retval) ”
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_5 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_5 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (MaxResult retval_3 retval_4 retval_5 )) (PreH24 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH25 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH26 : (MaxResult L retval_2 retval_3 )) (PreH27 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH28 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH29 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH30 : (add = 0)) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n ))) (PreH40 : (0 <= q)) (PreH41 : (q <= (k - 1 ))) (PreH42 : (QuotientBlock k L R_2 q )) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : (0 <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best )) (PreH48 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= retval) ”
  &&  “ (retval <= 1000000000000) ”
  &&  “ ((-1000000000000) <= (((((k - x ) + 0 ) + (2 * n ) ) - x ) ÷ (q + 1 ) )) ”
  &&  “ ((((((k - x ) + 0 ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) <= 1000000000000) ”
).

Definition check_partial_solve_wit_16_pure_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_5 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_5 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (MaxResult retval_3 retval_4 retval_5 )) (PreH24 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH25 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH26 : (MaxResult L retval_2 retval_3 )) (PreH27 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH28 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH29 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH30 : (add = 0)) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n ))) (PreH40 : (0 <= q)) (PreH41 : (q <= (k - 1 ))) (PreH42 : (QuotientBlock k L R_2 q )) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : (0 <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best )) (PreH48 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= retval) ”
.

Definition check_partial_solve_wit_16_pure_split_goal_2 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_5 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_5 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (MaxResult retval_3 retval_4 retval_5 )) (PreH24 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH25 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH26 : (MaxResult L retval_2 retval_3 )) (PreH27 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH28 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH29 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH30 : (add = 0)) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n ))) (PreH40 : (0 <= q)) (PreH41 : (q <= (k - 1 ))) (PreH42 : (QuotientBlock k L R_2 q )) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : (0 <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best )) (PreH48 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ (retval <= 1000000000000) ”
.

Definition check_partial_solve_wit_16_pure_split_goal_3 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_5 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_5 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (MaxResult retval_3 retval_4 retval_5 )) (PreH24 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH25 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH26 : (MaxResult L retval_2 retval_3 )) (PreH27 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH28 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH29 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH30 : (add = 0)) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n ))) (PreH40 : (0 <= q)) (PreH41 : (q <= (k - 1 ))) (PreH42 : (QuotientBlock k L R_2 q )) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : (0 <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best )) (PreH48 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= (((((k - x ) + 0 ) + (2 * n ) ) - x ) ÷ (q + 1 ) )) ”
.

Definition check_partial_solve_wit_16_pure_split_goal_4 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (R_2 <= INT64_MAX)) (PreH8 : (L <= INT64_MAX)) (PreH9 : (((k - x ) + add ) <= INT64_MAX)) (PreH10 : (retval_5 <= INT64_MAX)) (PreH11 : (retval <= INT64_MAX)) (PreH12 : (old_best >= INT64_MIN)) (PreH13 : (add >= INT64_MIN)) (PreH14 : (k >= INT64_MIN)) (PreH15 : (x >= INT64_MIN)) (PreH16 : (n >= INT64_MIN)) (PreH17 : (q >= INT64_MIN)) (PreH18 : (R_2 >= INT64_MIN)) (PreH19 : (L >= INT64_MIN)) (PreH20 : (((k - x ) + add ) >= INT64_MIN)) (PreH21 : (retval_5 >= INT64_MIN)) (PreH22 : (retval >= INT64_MIN)) (PreH23 : (MaxResult retval_3 retval_4 retval_5 )) (PreH24 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH25 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH26 : (MaxResult L retval_2 retval_3 )) (PreH27 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH28 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH29 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH30 : (add = 0)) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000000000)) (PreH33 : (1 <= x)) (PreH34 : (x <= n)) (PreH35 : (1 <= k)) (PreH36 : (k <= 100000000000)) (PreH37 : (n <= L)) (PreH38 : (L <= R_2)) (PreH39 : (R_2 <= (2 * n ))) (PreH40 : (0 <= q)) (PreH41 : (q <= (k - 1 ))) (PreH42 : (QuotientBlock k L R_2 q )) (PreH43 : ((-1) <= old_best)) (PreH44 : (old_best <= n)) (PreH45 : (0 <= add)) (PreH46 : (add <= 1)) (PreH47 : (CandySearchBlock n x k L R_2 add old_best )) (PreH48 : (q <> 0)),
  ((( &( "hi" ) )) # Int64  |-> retval)
  **  ((( &( "lo" ) )) # Int64  |-> retval_5)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((((k - x ) + 0 ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) <= 1000000000000) ”
.

Definition check_partial_solve_wit_16_aux :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (MaxResult retval_3 retval_4 retval_5 )) (PreH2 : (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) ))) (PreH4 : (MaxResult L retval_2 retval_3 )) (PreH5 : (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x ))) (PreH6 : ((((k - x ) + add ) - x ) <= (retval_2 * q ))) (PreH7 : (MinResult R_2 (((k - x ) + add ) ÷ q ) retval )) (PreH8 : (add = 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000000000)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (1 <= k)) (PreH14 : (k <= 100000000000)) (PreH15 : (n <= L)) (PreH16 : (L <= R_2)) (PreH17 : (R_2 <= (2 * n ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : (QuotientBlock k L R_2 q )) (PreH21 : ((-1) <= old_best)) (PreH22 : (old_best <= n)) (PreH23 : (0 <= add)) (PreH24 : (add <= 1)) (PreH25 : (CandySearchBlock n x k L R_2 add old_best )) (PreH26 : (q <> 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= retval) ”
  &&  “ (retval <= 1000000000000) ”
  &&  “ ((-1000000000000) <= (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) )) ”
  &&  “ ((((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) <= 1000000000000) ”
  &&  “ (MaxResult retval_3 retval_4 retval_5 ) ”
  &&  “ (((retval_4 - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n )) ”
  &&  “ ((((k - x ) + add ) + n ) <= (retval_4 * (q + 1 ) )) ”
  &&  “ (MaxResult L retval_2 retval_3 ) ”
  &&  “ (((retval_2 - 1 ) * q ) < (((k - x ) + add ) - x )) ”
  &&  “ ((((k - x ) + add ) - x ) <= (retval_2 * q )) ”
  &&  “ (MinResult R_2 (((k - x ) + add ) ÷ q ) retval ) ”
  &&  “ (add = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q <> 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_16 := check_partial_solve_wit_16_pure -> check_partial_solve_wit_16_aux.

Definition check_partial_solve_wit_17_pure :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (((k - x ) + add ) >= 0)) (PreH6 : (add = 0)) (PreH7 : (add = 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((((k - x ) + 0 ) + (2 * n ) ) - x ) ÷ (0 + 1 ) ) <= 1000000000000) ”
  &&  “ ((-1000000000000) <= (((((k - x ) + 0 ) + (2 * n ) ) - x ) ÷ (0 + 1 ) )) ”
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (L <= INT64_MAX)) (PreH8 : (((k - x ) + add ) <= INT64_MAX)) (PreH9 : (retval_2 <= INT64_MAX)) (PreH10 : (R_2 <= INT64_MAX)) (PreH11 : (old_best >= INT64_MIN)) (PreH12 : (add >= INT64_MIN)) (PreH13 : (k >= INT64_MIN)) (PreH14 : (x >= INT64_MIN)) (PreH15 : (n >= INT64_MIN)) (PreH16 : (q >= INT64_MIN)) (PreH17 : (L >= INT64_MIN)) (PreH18 : (((k - x ) + add ) >= INT64_MIN)) (PreH19 : (retval_2 >= INT64_MIN)) (PreH20 : (R_2 >= INT64_MIN)) (PreH21 : (MaxResult L retval retval_2 )) (PreH22 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH23 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH24 : (((k - x ) + add ) <= x)) (PreH25 : (((k - x ) + add ) >= 0)) (PreH26 : (add = 0)) (PreH27 : (add = 0)) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000000000)) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= k)) (PreH33 : (k <= 100000000000)) (PreH34 : (n <= L)) (PreH35 : (L <= R_2)) (PreH36 : (R_2 <= (2 * n ))) (PreH37 : (0 <= q)) (PreH38 : (q <= (k - 1 ))) (PreH39 : (QuotientBlock k L R_2 q )) (PreH40 : ((-1) <= old_best)) (PreH41 : (old_best <= n)) (PreH42 : (0 <= add)) (PreH43 : (add <= 1)) (PreH44 : (CandySearchBlock n x k L R_2 add old_best )) (PreH45 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= (((((k - x ) + 0 ) + (2 * n ) ) - x ) ÷ (0 + 1 ) )) ”
  &&  “ ((((((k - x ) + 0 ) + (2 * n ) ) - x ) ÷ (0 + 1 ) ) <= 1000000000000) ”
).

Definition check_partial_solve_wit_17_pure_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (L <= INT64_MAX)) (PreH8 : (((k - x ) + add ) <= INT64_MAX)) (PreH9 : (retval_2 <= INT64_MAX)) (PreH10 : (R_2 <= INT64_MAX)) (PreH11 : (old_best >= INT64_MIN)) (PreH12 : (add >= INT64_MIN)) (PreH13 : (k >= INT64_MIN)) (PreH14 : (x >= INT64_MIN)) (PreH15 : (n >= INT64_MIN)) (PreH16 : (q >= INT64_MIN)) (PreH17 : (L >= INT64_MIN)) (PreH18 : (((k - x ) + add ) >= INT64_MIN)) (PreH19 : (retval_2 >= INT64_MIN)) (PreH20 : (R_2 >= INT64_MIN)) (PreH21 : (MaxResult L retval retval_2 )) (PreH22 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH23 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH24 : (((k - x ) + add ) <= x)) (PreH25 : (((k - x ) + add ) >= 0)) (PreH26 : (add = 0)) (PreH27 : (add = 0)) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000000000)) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= k)) (PreH33 : (k <= 100000000000)) (PreH34 : (n <= L)) (PreH35 : (L <= R_2)) (PreH36 : (R_2 <= (2 * n ))) (PreH37 : (0 <= q)) (PreH38 : (q <= (k - 1 ))) (PreH39 : (QuotientBlock k L R_2 q )) (PreH40 : ((-1) <= old_best)) (PreH41 : (old_best <= n)) (PreH42 : (0 <= add)) (PreH43 : (add <= 1)) (PreH44 : (CandySearchBlock n x k L R_2 add old_best )) (PreH45 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= (((((k - x ) + 0 ) + (2 * n ) ) - x ) ÷ (0 + 1 ) )) ”
.

Definition check_partial_solve_wit_17_pure_split_goal_2 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (L <= INT64_MAX)) (PreH8 : (((k - x ) + add ) <= INT64_MAX)) (PreH9 : (retval_2 <= INT64_MAX)) (PreH10 : (R_2 <= INT64_MAX)) (PreH11 : (old_best >= INT64_MIN)) (PreH12 : (add >= INT64_MIN)) (PreH13 : (k >= INT64_MIN)) (PreH14 : (x >= INT64_MIN)) (PreH15 : (n >= INT64_MIN)) (PreH16 : (q >= INT64_MIN)) (PreH17 : (L >= INT64_MIN)) (PreH18 : (((k - x ) + add ) >= INT64_MIN)) (PreH19 : (retval_2 >= INT64_MIN)) (PreH20 : (R_2 >= INT64_MIN)) (PreH21 : (MaxResult L retval retval_2 )) (PreH22 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH23 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH24 : (((k - x ) + add ) <= x)) (PreH25 : (((k - x ) + add ) >= 0)) (PreH26 : (add = 0)) (PreH27 : (add = 0)) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000000000)) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= k)) (PreH33 : (k <= 100000000000)) (PreH34 : (n <= L)) (PreH35 : (L <= R_2)) (PreH36 : (R_2 <= (2 * n ))) (PreH37 : (0 <= q)) (PreH38 : (q <= (k - 1 ))) (PreH39 : (QuotientBlock k L R_2 q )) (PreH40 : ((-1) <= old_best)) (PreH41 : (old_best <= n)) (PreH42 : (0 <= add)) (PreH43 : (add <= 1)) (PreH44 : (CandySearchBlock n x k L R_2 add old_best )) (PreH45 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((((k - x ) + 0 ) + (2 * n ) ) - x ) ÷ (0 + 1 ) ) <= 1000000000000) ”
.

Definition check_partial_solve_wit_17_aux :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (((k - x ) + add ) >= 0)) (PreH6 : (add = 0)) (PreH7 : (add = 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= R_2) ”
  &&  “ (R_2 <= 1000000000000) ”
  &&  “ ((-1000000000000) <= (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) )) ”
  &&  “ ((((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) <= 1000000000000) ”
  &&  “ (MaxResult L retval retval_2 ) ”
  &&  “ (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n )) ”
  &&  “ ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) )) ”
  &&  “ (((k - x ) + add ) <= x) ”
  &&  “ (((k - x ) + add ) >= 0) ”
  &&  “ (add = 0) ”
  &&  “ (add = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q = 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_17 := check_partial_solve_wit_17_pure -> check_partial_solve_wit_17_aux.

Definition check_partial_solve_wit_18_pure :=
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (add <> 0)) (PreH6 : (((k - x ) + add ) >= 1)) (PreH7 : (add <> 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (0 + 1 ) ) <= 1000000000000) ”
  &&  “ ((-1000000000000) <= (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (0 + 1 ) )) ”
) \/
(
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (L <= INT64_MAX)) (PreH8 : (((k - x ) + add ) <= INT64_MAX)) (PreH9 : (retval_2 <= INT64_MAX)) (PreH10 : (R_2 <= INT64_MAX)) (PreH11 : (old_best >= INT64_MIN)) (PreH12 : (add >= INT64_MIN)) (PreH13 : (k >= INT64_MIN)) (PreH14 : (x >= INT64_MIN)) (PreH15 : (n >= INT64_MIN)) (PreH16 : (q >= INT64_MIN)) (PreH17 : (L >= INT64_MIN)) (PreH18 : (((k - x ) + add ) >= INT64_MIN)) (PreH19 : (retval_2 >= INT64_MIN)) (PreH20 : (R_2 >= INT64_MIN)) (PreH21 : (MaxResult L retval retval_2 )) (PreH22 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH23 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH24 : (((k - x ) + add ) <= x)) (PreH25 : (add <> 0)) (PreH26 : (((k - x ) + add ) >= 1)) (PreH27 : (add <> 0)) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000000000)) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= k)) (PreH33 : (k <= 100000000000)) (PreH34 : (n <= L)) (PreH35 : (L <= R_2)) (PreH36 : (R_2 <= (2 * n ))) (PreH37 : (0 <= q)) (PreH38 : (q <= (k - 1 ))) (PreH39 : (QuotientBlock k L R_2 q )) (PreH40 : ((-1) <= old_best)) (PreH41 : (old_best <= n)) (PreH42 : (0 <= add)) (PreH43 : (add <= 1)) (PreH44 : (CandySearchBlock n x k L R_2 add old_best )) (PreH45 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (0 + 1 ) )) ”
  &&  “ ((((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (0 + 1 ) ) <= 1000000000000) ”
).

Definition check_partial_solve_wit_18_pure_split_goal_1 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (L <= INT64_MAX)) (PreH8 : (((k - x ) + add ) <= INT64_MAX)) (PreH9 : (retval_2 <= INT64_MAX)) (PreH10 : (R_2 <= INT64_MAX)) (PreH11 : (old_best >= INT64_MIN)) (PreH12 : (add >= INT64_MIN)) (PreH13 : (k >= INT64_MIN)) (PreH14 : (x >= INT64_MIN)) (PreH15 : (n >= INT64_MIN)) (PreH16 : (q >= INT64_MIN)) (PreH17 : (L >= INT64_MIN)) (PreH18 : (((k - x ) + add ) >= INT64_MIN)) (PreH19 : (retval_2 >= INT64_MIN)) (PreH20 : (R_2 >= INT64_MIN)) (PreH21 : (MaxResult L retval retval_2 )) (PreH22 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH23 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH24 : (((k - x ) + add ) <= x)) (PreH25 : (add <> 0)) (PreH26 : (((k - x ) + add ) >= 1)) (PreH27 : (add <> 0)) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000000000)) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= k)) (PreH33 : (k <= 100000000000)) (PreH34 : (n <= L)) (PreH35 : (L <= R_2)) (PreH36 : (R_2 <= (2 * n ))) (PreH37 : (0 <= q)) (PreH38 : (q <= (k - 1 ))) (PreH39 : (QuotientBlock k L R_2 q )) (PreH40 : ((-1) <= old_best)) (PreH41 : (old_best <= n)) (PreH42 : (0 <= add)) (PreH43 : (add <= 1)) (PreH44 : (CandySearchBlock n x k L R_2 add old_best )) (PreH45 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (0 + 1 ) )) ”
.

Definition check_partial_solve_wit_18_pure_split_goal_2 :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (old_best <= INT64_MAX)) (PreH2 : (add <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (n <= INT64_MAX)) (PreH6 : (q <= INT64_MAX)) (PreH7 : (L <= INT64_MAX)) (PreH8 : (((k - x ) + add ) <= INT64_MAX)) (PreH9 : (retval_2 <= INT64_MAX)) (PreH10 : (R_2 <= INT64_MAX)) (PreH11 : (old_best >= INT64_MIN)) (PreH12 : (add >= INT64_MIN)) (PreH13 : (k >= INT64_MIN)) (PreH14 : (x >= INT64_MIN)) (PreH15 : (n >= INT64_MIN)) (PreH16 : (q >= INT64_MIN)) (PreH17 : (L >= INT64_MIN)) (PreH18 : (((k - x ) + add ) >= INT64_MIN)) (PreH19 : (retval_2 >= INT64_MIN)) (PreH20 : (R_2 >= INT64_MIN)) (PreH21 : (MaxResult L retval retval_2 )) (PreH22 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH23 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH24 : (((k - x ) + add ) <= x)) (PreH25 : (add <> 0)) (PreH26 : (((k - x ) + add ) >= 1)) (PreH27 : (add <> 0)) (PreH28 : (1 <= n)) (PreH29 : (n <= 100000000000)) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= k)) (PreH33 : (k <= 100000000000)) (PreH34 : (n <= L)) (PreH35 : (L <= R_2)) (PreH36 : (R_2 <= (2 * n ))) (PreH37 : (0 <= q)) (PreH38 : (q <= (k - 1 ))) (PreH39 : (QuotientBlock k L R_2 q )) (PreH40 : ((-1) <= old_best)) (PreH41 : (old_best <= n)) (PreH42 : (0 <= add)) (PreH43 : (add <= 1)) (PreH44 : (CandySearchBlock n x k L R_2 add old_best )) (PreH45 : (q = 0)),
  ((( &( "hi" ) )) # Int64  |-> R_2)
  **  ((( &( "lo" ) )) # Int64  |-> retval_2)
  **  ((( &( "c" ) )) # Int64  |-> ((k - x ) + add ))
  **  ((( &( "L" ) )) # Int64  |-> L)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "add" ) )) # Int64  |-> add)
  **  ((( &( "best" ) )) # Ptr  |-> best)
  **  ((best) # Int64  |-> old_best)
|--
  “ ((((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (0 + 1 ) ) <= 1000000000000) ”
.

Definition check_partial_solve_wit_18_aux :=
forall (old_best: Z) (L: Z) (R_2: Z) (q: Z) (n: Z) (x: Z) (k: Z) (add: Z) (best: Z) (retval: Z) (retval_2: Z)  (PreH1 : (MaxResult L retval retval_2 )) (PreH2 : (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n ))) (PreH3 : ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) ))) (PreH4 : (((k - x ) + add ) <= x)) (PreH5 : (add <> 0)) (PreH6 : (((k - x ) + add ) >= 1)) (PreH7 : (add <> 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000000000)) (PreH10 : (1 <= x)) (PreH11 : (x <= n)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (n <= L)) (PreH15 : (L <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k L R_2 q )) (PreH20 : ((-1) <= old_best)) (PreH21 : (old_best <= n)) (PreH22 : (0 <= add)) (PreH23 : (add <= 1)) (PreH24 : (CandySearchBlock n x k L R_2 add old_best )) (PreH25 : (q = 0)),
  ((best) # Int64  |-> old_best)
|--
  “ ((-1000000000000) <= R_2) ”
  &&  “ (R_2 <= 1000000000000) ”
  &&  “ ((-1000000000000) <= (((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) )) ”
  &&  “ ((((((k - x ) + add ) + (2 * n ) ) - x ) ÷ (q + 1 ) ) <= 1000000000000) ”
  &&  “ (MaxResult L retval retval_2 ) ”
  &&  “ (((retval - 1 ) * (q + 1 ) ) < (((k - x ) + add ) + n )) ”
  &&  “ ((((k - x ) + add ) + n ) <= (retval * (q + 1 ) )) ”
  &&  “ (((k - x ) + add ) <= x) ”
  &&  “ (add <> 0) ”
  &&  “ (((k - x ) + add ) >= 1) ”
  &&  “ (add <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k L R_2 q ) ”
  &&  “ ((-1) <= old_best) ”
  &&  “ (old_best <= n) ”
  &&  “ (0 <= add) ”
  &&  “ (add <= 1) ”
  &&  “ (CandySearchBlock n x k L R_2 add old_best ) ”
  &&  “ (q = 0) ”
  &&  ((best) # Int64  |-> old_best)
.

Definition check_partial_solve_wit_18 := check_partial_solve_wit_18_pure -> check_partial_solve_wit_18_aux.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  ((( &( "best" ) )) # Int64  |->_)
  **  ((( &( "z" ) )) # Int64  |-> (k - 1 ))
  **  ((( &( "x" ) )) # Int64  |-> ((((r - l ) + n ) % ( n ) ) + 1 ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  ((( &( "best" ) )) # Int64  |->_)
  **  ((( &( "z" ) )) # Int64  |-> (k - 1 ))
  **  ((( &( "x" ) )) # Int64  |-> ((((r - l ) + n ) % ( n ) ) + 1 ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  ((( &( "z" ) )) # Int64  |->_)
  **  ((( &( "x" ) )) # Int64  |-> ((((r - l ) + n ) % ( n ) ) + 1 ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ ((k - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (k - 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  ((( &( "z" ) )) # Int64  |->_)
  **  ((( &( "x" ) )) # Int64  |-> ((((r - l ) + n ) % ( n ) ) + 1 ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
(
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  ((( &( "x" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (((((r - l ) + n ) % ( n ) ) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((r - l ) + n ) % ( n ) ) + 1 )) ”
) \/
(
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  ((( &( "x" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (((((r - l ) + n ) % ( n ) ) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((r - l ) + n ) % ( n ) ) + 1 )) ”
).

Definition solver_safety_wit_5_split_goal_1 :=
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  ((( &( "x" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (((((r - l ) + n ) % ( n ) ) + 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_5_split_goal_2 :=
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  ((( &( "x" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ ((INT64_MIN) <= ((((r - l ) + n ) % ( n ) ) + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  ((( &( "x" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ ((((r - l ) + n ) <> (INT64_MIN)) \/ (n <> (-1))) ”
  &&  “ (n <> 0) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  ((( &( "x" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (((r - l ) + n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((r - l ) + n )) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  ((( &( "x" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ ((r - l ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (r - l )) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  ((( &( "x" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH2 : (z = (k - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 100000000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= n)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (n <= cur)) (PreH14 : (cur <= (2 * n ))) (PreH15 : ((-1) <= best)) (PreH16 : (best <= n)) (PreH17 : (CandySearchPrefix n x k cur best )),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((2 * n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * n )) ”
.

Definition solver_safety_wit_11 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH2 : (z = (k - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 100000000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= n)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (n <= cur)) (PreH14 : (cur <= (2 * n ))) (PreH15 : ((-1) <= best)) (PreH16 : (best <= n)) (PreH17 : (CandySearchPrefix n x k cur best )),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_12 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : (cur > (2 * n ))) (PreH2 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH3 : (z = (k - 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= (2 * n ))) (PreH16 : ((-1) <= best)) (PreH17 : (best <= n)) (PreH18 : (CandySearchPrefix n x k cur best )),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ False ”
.

Definition solver_safety_wit_13 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ cur ) <> 0)) (PreH2 : (cur <= (2 * n ))) (PreH3 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH4 : (z = (k - 1 ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= n)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= x)) (PreH14 : (x <= n)) (PreH15 : (n <= cur)) (PreH16 : (cur <= (2 * n ))) (PreH17 : ((-1) <= best)) (PreH18 : (best <= n)) (PreH19 : (CandySearchPrefix n x k cur best )),
  ((( &( "R" ) )) # Int64  |->_)
  **  ((( &( "q" ) )) # Int64  |-> (z ÷ cur ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((z <> (INT64_MIN)) \/ ((z ÷ cur ) <> (-1))) ”
  &&  “ ((z ÷ cur ) <> 0) ”
.

Definition solver_safety_wit_14 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ cur ) = 0)) (PreH2 : (cur <= (2 * n ))) (PreH3 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH4 : (z = (k - 1 ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= n)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= x)) (PreH14 : (x <= n)) (PreH15 : (n <= cur)) (PreH16 : (cur <= (2 * n ))) (PreH17 : ((-1) <= best)) (PreH18 : (best <= n)) (PreH19 : (CandySearchPrefix n x k cur best )),
  ((( &( "R" ) )) # Int64  |->_)
  **  ((( &( "q" ) )) # Int64  |-> (z ÷ cur ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((2 * n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * n )) ”
.

Definition solver_safety_wit_15 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ cur ) = 0)) (PreH2 : (cur <= (2 * n ))) (PreH3 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH4 : (z = (k - 1 ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= n)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= x)) (PreH14 : (x <= n)) (PreH15 : (n <= cur)) (PreH16 : (cur <= (2 * n ))) (PreH17 : ((-1) <= best)) (PreH18 : (best <= n)) (PreH19 : (CandySearchPrefix n x k cur best )),
  ((( &( "R" ) )) # Int64  |->_)
  **  ((( &( "q" ) )) # Int64  |-> (z ÷ cur ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_16 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : (cur <= (2 * n ))) (PreH2 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH3 : (z = (k - 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= (2 * n ))) (PreH16 : ((-1) <= best)) (PreH17 : (best <= n)) (PreH18 : (CandySearchPrefix n x k cur best )),
  ((( &( "q" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((z <> (INT64_MIN)) \/ (cur <> (-1))) ”
  &&  “ (cur <> 0) ”
.

Definition solver_safety_wit_17 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ cur ) = 0)) (PreH2 : (cur <= (2 * n ))) (PreH3 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH4 : (z = (k - 1 ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= n)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= x)) (PreH14 : (x <= n)) (PreH15 : (n <= cur)) (PreH16 : (cur <= (2 * n ))) (PreH17 : ((-1) <= best)) (PreH18 : (best <= n)) (PreH19 : (CandySearchPrefix n x k cur best )),
  ((( &( "R" ) )) # Int64  |-> (2 * n ))
  **  ((( &( "q" ) )) # Int64  |-> (z ÷ cur ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((2 * n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * n )) ”
.

Definition solver_safety_wit_18 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ cur ) <> 0)) (PreH2 : (cur <= (2 * n ))) (PreH3 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH4 : (z = (k - 1 ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= n)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= x)) (PreH14 : (x <= n)) (PreH15 : (n <= cur)) (PreH16 : (cur <= (2 * n ))) (PreH17 : ((-1) <= best)) (PreH18 : (best <= n)) (PreH19 : (CandySearchPrefix n x k cur best )),
  ((( &( "R" ) )) # Int64  |-> (z ÷ (z ÷ cur ) ))
  **  ((( &( "q" ) )) # Int64  |-> (z ÷ cur ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((2 * n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * n )) ”
.

Definition solver_safety_wit_19 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ cur ) <> 0)) (PreH2 : (cur <= (2 * n ))) (PreH3 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH4 : (z = (k - 1 ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= n)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= x)) (PreH14 : (x <= n)) (PreH15 : (n <= cur)) (PreH16 : (cur <= (2 * n ))) (PreH17 : ((-1) <= best)) (PreH18 : (best <= n)) (PreH19 : (CandySearchPrefix n x k cur best )),
  ((( &( "R" ) )) # Int64  |-> (z ÷ (z ÷ cur ) ))
  **  ((( &( "q" ) )) # Int64  |-> (z ÷ cur ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_20 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ cur ) = 0)) (PreH2 : (cur <= (2 * n ))) (PreH3 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH4 : (z = (k - 1 ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000000000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100000000000)) (PreH9 : (1 <= l)) (PreH10 : (l <= n)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= x)) (PreH14 : (x <= n)) (PreH15 : (n <= cur)) (PreH16 : (cur <= (2 * n ))) (PreH17 : ((-1) <= best)) (PreH18 : (best <= n)) (PreH19 : (CandySearchPrefix n x k cur best )),
  ((( &( "R" ) )) # Int64  |-> (2 * n ))
  **  ((( &( "q" ) )) # Int64  |-> (z ÷ cur ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_21 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((2 * n ) > (2 * n ))) (PreH2 : ((z ÷ cur ) = 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  ((( &( "R" ) )) # Int64  |-> (2 * n ))
  **  ((( &( "q" ) )) # Int64  |-> (z ÷ cur ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ False ”
.

Definition solver_safety_wit_22 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) > (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  ((( &( "R" ) )) # Int64  |-> (z ÷ (z ÷ cur ) ))
  **  ((( &( "q" ) )) # Int64  |-> (z ÷ cur ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((2 * n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * n )) ”
.

Definition solver_safety_wit_23 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) > (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  ((( &( "R" ) )) # Int64  |-> (z ÷ (z ÷ cur ) ))
  **  ((( &( "q" ) )) # Int64  |-> (z ÷ cur ))
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_24 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (q: Z) (cur: Z) (R_2: Z) (best: Z)  (PreH1 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH2 : (z = (k - 1 ))) (PreH3 : (q = (z ÷ cur ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k cur R_2 q )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchBlock n x k cur R_2 0 best )),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_25 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (q: Z) (cur: Z) (R_2: Z) (best: Z) (new_best: Z)  (PreH1 : ((-1) <= new_best)) (PreH2 : (new_best <= n)) (PreH3 : (CandySearchBlock n x k cur R_2 (0 + 1 ) new_best )) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (q = (z ÷ cur ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (1 <= l)) (PreH12 : (l <= n)) (PreH13 : (1 <= r)) (PreH14 : (r <= n)) (PreH15 : (1 <= x)) (PreH16 : (x <= n)) (PreH17 : (n <= cur)) (PreH18 : (cur <= R_2)) (PreH19 : (R_2 <= (2 * n ))) (PreH20 : (0 <= q)) (PreH21 : (q <= (k - 1 ))) (PreH22 : (QuotientBlock k cur R_2 q )) (PreH23 : ((-1) <= best)) (PreH24 : (best <= n)) (PreH25 : (CandySearchBlock n x k cur R_2 0 best )),
  ((( &( "best" ) )) # Int64  |-> new_best)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_26 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (R_2: Z) (q: Z) (best: Z)  (PreH1 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH2 : (z = (k - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 100000000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= n)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (n <= cur)) (PreH14 : (cur <= R_2)) (PreH15 : (R_2 <= (2 * n ))) (PreH16 : (q = (z ÷ cur ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : ((-1) <= best)) (PreH20 : (best <= n)) (PreH21 : (CandySearchPrefix n x k (R_2 + 1 ) best )),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((2 * n ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * n )) ”
.

Definition solver_safety_wit_27 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (R_2: Z) (q: Z) (best: Z)  (PreH1 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH2 : (z = (k - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 100000000000)) (PreH7 : (1 <= l)) (PreH8 : (l <= n)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= x)) (PreH12 : (x <= n)) (PreH13 : (n <= cur)) (PreH14 : (cur <= R_2)) (PreH15 : (R_2 <= (2 * n ))) (PreH16 : (q = (z ÷ cur ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : ((-1) <= best)) (PreH20 : (best <= n)) (PreH21 : (CandySearchPrefix n x k (R_2 + 1 ) best )),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_28 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (R_2: Z) (q: Z) (best: Z)  (PreH1 : (R_2 <> (2 * n ))) (PreH2 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH3 : (z = (k - 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (q = (z ÷ cur ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchPrefix n x k (R_2 + 1 ) best )),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ ((R_2 + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (R_2 + 1 )) ”
.

Definition solver_safety_wit_29 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (R_2: Z) (q: Z) (best: Z)  (PreH1 : (R_2 <> (2 * n ))) (PreH2 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH3 : (z = (k - 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (q = (z ÷ cur ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchPrefix n x k (R_2 + 1 ) best )),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "l" ) )) # Int64  |-> l)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "z" ) )) # Int64  |-> z)
  **  ((( &( "cur" ) )) # Int64  |-> cur)
  **  ((( &( "R" ) )) # Int64  |-> R_2)
  **  ((( &( "q" ) )) # Int64  |-> q)
  **  ((( &( "best" ) )) # Int64  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  TT && emp 
|--
  “ (((((r - l ) + n ) % ( n ) ) + 1 ) = ((((r - l ) + n ) % ( n ) ) + 1 )) ”
  &&  “ ((k - 1 ) = (k - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= n) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= ((((r - l ) + n ) % ( n ) ) + 1 )) ”
  &&  “ (((((r - l ) + n ) % ( n ) ) + 1 ) <= n) ”
  &&  “ (n <= n) ”
  &&  “ (n <= (2 * n )) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) <= n) ”
  &&  “ (CandySearchPrefix n ((((r - l ) + n ) % ( n ) ) + 1 ) k n (-1) ) ”
  &&  emp
) \/
(
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  TT && emp 
|--
  “ (CandySearchPrefix n ((((r - l ) + n ) % ( n ) ) + 1 ) k n (-1) ) ”
  &&  “ (((((r - l ) + n ) % ( n ) ) + 1 ) <= n) ”
  &&  “ (1 <= ((((r - l ) + n ) % ( n ) ) + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  (CandySearchPrefix n ((((r - l ) + n ) % ( n ) ) + 1 ) k n (-1) )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  (((((r - l ) + n ) % ( n ) ) + 1 ) <= n)
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (n: Z) (l: Z) (r: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000000000)) (PreH5 : (1 <= l)) (PreH6 : (l <= n)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)),
  (1 <= ((((r - l ) + n ) % ( n ) ) + 1 ))
.

Definition solver_entail_wit_2_1 :=
(
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) > (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  TT && emp 
|--
  “ (x = ((((r - l ) + n ) % ( n ) ) + 1 )) ”
  &&  “ (z = (k - 1 )) ”
  &&  “ ((z ÷ cur ) = (z ÷ cur )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= n) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (n <= cur) ”
  &&  “ (cur <= (2 * n )) ”
  &&  “ ((2 * n ) <= (2 * n )) ”
  &&  “ (0 <= (z ÷ cur )) ”
  &&  “ ((z ÷ cur ) <= (k - 1 )) ”
  &&  “ (QuotientBlock k cur (2 * n ) (z ÷ cur ) ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= n) ”
  &&  “ (CandySearchBlock n x k cur (2 * n ) 0 best ) ”
  &&  emp
) \/
(
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) > (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  TT && emp 
|--
  “ (CandySearchBlock n ((((r - l ) + n ) % ( n ) ) + 1 ) k cur (2 * n ) 0 best ) ”
  &&  “ (QuotientBlock k cur (2 * n ) ((k - 1 ) ÷ cur ) ) ”
  &&  “ (((k - 1 ) ÷ cur ) <= (k - 1 )) ”
  &&  “ (0 <= ((k - 1 ) ÷ cur )) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) > (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  (CandySearchBlock n ((((r - l ) + n ) % ( n ) ) + 1 ) k cur (2 * n ) 0 best )
.

Definition solver_entail_wit_2_1_split_goal_2 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) > (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  (QuotientBlock k cur (2 * n ) ((k - 1 ) ÷ cur ) )
.

Definition solver_entail_wit_2_1_split_goal_3 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) > (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  (((k - 1 ) ÷ cur ) <= (k - 1 ))
.

Definition solver_entail_wit_2_1_split_goal_4 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) > (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  (0 <= ((k - 1 ) ÷ cur ))
.

Definition solver_entail_wit_2_2 :=
(
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) <= (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  TT && emp 
|--
  “ (x = ((((r - l ) + n ) % ( n ) ) + 1 )) ”
  &&  “ (z = (k - 1 )) ”
  &&  “ ((z ÷ cur ) = (z ÷ cur )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= n) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (n <= cur) ”
  &&  “ (cur <= (z ÷ (z ÷ cur ) )) ”
  &&  “ ((z ÷ (z ÷ cur ) ) <= (2 * n )) ”
  &&  “ (0 <= (z ÷ cur )) ”
  &&  “ ((z ÷ cur ) <= (k - 1 )) ”
  &&  “ (QuotientBlock k cur (z ÷ (z ÷ cur ) ) (z ÷ cur ) ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= n) ”
  &&  “ (CandySearchBlock n x k cur (z ÷ (z ÷ cur ) ) 0 best ) ”
  &&  emp
) \/
(
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) <= (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  TT && emp 
|--
  “ (CandySearchBlock n ((((r - l ) + n ) % ( n ) ) + 1 ) k cur ((k - 1 ) ÷ ((k - 1 ) ÷ cur ) ) 0 best ) ”
  &&  “ (QuotientBlock k cur ((k - 1 ) ÷ ((k - 1 ) ÷ cur ) ) ((k - 1 ) ÷ cur ) ) ”
  &&  “ (((k - 1 ) ÷ cur ) <= (k - 1 )) ”
  &&  “ (0 <= ((k - 1 ) ÷ cur )) ”
  &&  “ (cur <= ((k - 1 ) ÷ ((k - 1 ) ÷ cur ) )) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) <= (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  (CandySearchBlock n ((((r - l ) + n ) % ( n ) ) + 1 ) k cur ((k - 1 ) ÷ ((k - 1 ) ÷ cur ) ) 0 best )
.

Definition solver_entail_wit_2_2_split_goal_2 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) <= (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  (QuotientBlock k cur ((k - 1 ) ÷ ((k - 1 ) ÷ cur ) ) ((k - 1 ) ÷ cur ) )
.

Definition solver_entail_wit_2_2_split_goal_3 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) <= (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  (((k - 1 ) ÷ cur ) <= (k - 1 ))
.

Definition solver_entail_wit_2_2_split_goal_4 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) <= (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  (0 <= ((k - 1 ) ÷ cur ))
.

Definition solver_entail_wit_2_2_split_goal_5 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((z ÷ (z ÷ cur ) ) <= (2 * n ))) (PreH2 : ((z ÷ cur ) <> 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  (cur <= ((k - 1 ) ÷ ((k - 1 ) ÷ cur ) ))
.

Definition solver_entail_wit_2_3 :=
(
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((2 * n ) <= (2 * n ))) (PreH2 : ((z ÷ cur ) = 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  TT && emp 
|--
  “ (x = ((((r - l ) + n ) % ( n ) ) + 1 )) ”
  &&  “ (z = (k - 1 )) ”
  &&  “ ((z ÷ cur ) = (z ÷ cur )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= n) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (n <= cur) ”
  &&  “ (cur <= (2 * n )) ”
  &&  “ ((2 * n ) <= (2 * n )) ”
  &&  “ (0 <= (z ÷ cur )) ”
  &&  “ ((z ÷ cur ) <= (k - 1 )) ”
  &&  “ (QuotientBlock k cur (2 * n ) (z ÷ cur ) ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= n) ”
  &&  “ (CandySearchBlock n x k cur (2 * n ) 0 best ) ”
  &&  emp
) \/
(
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((2 * n ) <= (2 * n ))) (PreH2 : ((z ÷ cur ) = 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  TT && emp 
|--
  “ (CandySearchBlock n ((((r - l ) + n ) % ( n ) ) + 1 ) k cur (2 * n ) 0 best ) ”
  &&  “ (QuotientBlock k cur (2 * n ) ((k - 1 ) ÷ cur ) ) ”
  &&  emp
).

Definition solver_entail_wit_2_3_split_goal_1 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((2 * n ) <= (2 * n ))) (PreH2 : ((z ÷ cur ) = 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  (CandySearchBlock n ((((r - l ) + n ) % ( n ) ) + 1 ) k cur (2 * n ) 0 best )
.

Definition solver_entail_wit_2_3_split_goal_2 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (best: Z)  (PreH1 : ((2 * n ) <= (2 * n ))) (PreH2 : ((z ÷ cur ) = 0)) (PreH3 : (cur <= (2 * n ))) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000000000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 100000000000)) (PreH10 : (1 <= l)) (PreH11 : (l <= n)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= x)) (PreH15 : (x <= n)) (PreH16 : (n <= cur)) (PreH17 : (cur <= (2 * n ))) (PreH18 : ((-1) <= best)) (PreH19 : (best <= n)) (PreH20 : (CandySearchPrefix n x k cur best )),
  (QuotientBlock k cur (2 * n ) ((k - 1 ) ÷ cur ) )
.

Definition solver_entail_wit_3 :=
(
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (q: Z) (cur: Z) (R_2: Z) (best: Z) (new_best: Z) (new_best_2: Z)  (PreH1 : ((-1) <= new_best_2)) (PreH2 : (new_best_2 <= n)) (PreH3 : (CandySearchBlock n x k cur R_2 (1 + 1 ) new_best_2 )) (PreH4 : ((-1) <= new_best)) (PreH5 : (new_best <= n)) (PreH6 : (CandySearchBlock n x k cur R_2 (0 + 1 ) new_best )) (PreH7 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH8 : (z = (k - 1 ))) (PreH9 : (q = (z ÷ cur ))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (1 <= l)) (PreH15 : (l <= n)) (PreH16 : (1 <= r)) (PreH17 : (r <= n)) (PreH18 : (1 <= x)) (PreH19 : (x <= n)) (PreH20 : (n <= cur)) (PreH21 : (cur <= R_2)) (PreH22 : (R_2 <= (2 * n ))) (PreH23 : (0 <= q)) (PreH24 : (q <= (k - 1 ))) (PreH25 : (QuotientBlock k cur R_2 q )) (PreH26 : ((-1) <= best)) (PreH27 : (best <= n)) (PreH28 : (CandySearchBlock n x k cur R_2 0 best )),
  TT && emp 
|--
  “ (x = ((((r - l ) + n ) % ( n ) ) + 1 )) ”
  &&  “ (z = (k - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= n) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (n <= cur) ”
  &&  “ (cur <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (q = (z ÷ cur )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ ((-1) <= new_best_2) ”
  &&  “ (new_best_2 <= n) ”
  &&  “ (CandySearchPrefix n x k (R_2 + 1 ) new_best_2 ) ”
  &&  emp
) \/
(
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (q: Z) (cur: Z) (R_2: Z) (best: Z) (new_best: Z) (new_best_2: Z)  (PreH1 : ((-1) <= new_best_2)) (PreH2 : (new_best_2 <= n)) (PreH3 : (CandySearchBlock n x k cur R_2 (1 + 1 ) new_best_2 )) (PreH4 : ((-1) <= new_best)) (PreH5 : (new_best <= n)) (PreH6 : (CandySearchBlock n x k cur R_2 (0 + 1 ) new_best )) (PreH7 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH8 : (z = (k - 1 ))) (PreH9 : (q = (z ÷ cur ))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (1 <= l)) (PreH15 : (l <= n)) (PreH16 : (1 <= r)) (PreH17 : (r <= n)) (PreH18 : (1 <= x)) (PreH19 : (x <= n)) (PreH20 : (n <= cur)) (PreH21 : (cur <= R_2)) (PreH22 : (R_2 <= (2 * n ))) (PreH23 : (0 <= q)) (PreH24 : (q <= (k - 1 ))) (PreH25 : (QuotientBlock k cur R_2 q )) (PreH26 : ((-1) <= best)) (PreH27 : (best <= n)) (PreH28 : (CandySearchBlock n x k cur R_2 0 best )),
  TT && emp 
|--
  “ (CandySearchPrefix n ((((r - l ) + n ) % ( n ) ) + 1 ) k (R_2 + 1 ) new_best_2 ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (q: Z) (cur: Z) (R_2: Z) (best: Z) (new_best: Z) (new_best_2: Z)  (PreH1 : ((-1) <= new_best_2)) (PreH2 : (new_best_2 <= n)) (PreH3 : (CandySearchBlock n x k cur R_2 (1 + 1 ) new_best_2 )) (PreH4 : ((-1) <= new_best)) (PreH5 : (new_best <= n)) (PreH6 : (CandySearchBlock n x k cur R_2 (0 + 1 ) new_best )) (PreH7 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH8 : (z = (k - 1 ))) (PreH9 : (q = (z ÷ cur ))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000000000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 100000000000)) (PreH14 : (1 <= l)) (PreH15 : (l <= n)) (PreH16 : (1 <= r)) (PreH17 : (r <= n)) (PreH18 : (1 <= x)) (PreH19 : (x <= n)) (PreH20 : (n <= cur)) (PreH21 : (cur <= R_2)) (PreH22 : (R_2 <= (2 * n ))) (PreH23 : (0 <= q)) (PreH24 : (q <= (k - 1 ))) (PreH25 : (QuotientBlock k cur R_2 q )) (PreH26 : ((-1) <= best)) (PreH27 : (best <= n)) (PreH28 : (CandySearchBlock n x k cur R_2 0 best )),
  (CandySearchPrefix n ((((r - l ) + n ) % ( n ) ) + 1 ) k (R_2 + 1 ) new_best_2 )
.

Definition solver_entail_wit_4 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (R_2: Z) (q: Z) (best: Z)  (PreH1 : (R_2 <> (2 * n ))) (PreH2 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH3 : (z = (k - 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (q = (z ÷ cur ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchPrefix n x k (R_2 + 1 ) best )),
  TT && emp 
|--
  “ (x = ((((r - l ) + n ) % ( n ) ) + 1 )) ”
  &&  “ (z = (k - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= n) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (n <= (R_2 + 1 )) ”
  &&  “ ((R_2 + 1 ) <= (2 * n )) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= n) ”
  &&  “ (CandySearchPrefix n x k (R_2 + 1 ) best ) ”
  &&  emp
.

Definition solver_return_wit_1 :=
(
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (R_2: Z) (q: Z) (best: Z)  (PreH1 : (R_2 = (2 * n ))) (PreH2 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH3 : (z = (k - 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (q = (z ÷ cur ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchPrefix n x k (R_2 + 1 ) best )),
  TT && emp 
|--
  “ (Spec n l r k best ) ”
  &&  emp
) \/
(
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (R_2: Z) (q: Z) (best: Z)  (PreH1 : (R_2 = (2 * n ))) (PreH2 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH3 : (z = (k - 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (q = (z ÷ cur ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchPrefix n x k (R_2 + 1 ) best )),
  TT && emp 
|--
  “ (Spec n l r k best ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (cur: Z) (R_2: Z) (q: Z) (best: Z)  (PreH1 : (R_2 = (2 * n ))) (PreH2 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH3 : (z = (k - 1 ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (q = (z ÷ cur ))) (PreH18 : (0 <= q)) (PreH19 : (q <= (k - 1 ))) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchPrefix n x k (R_2 + 1 ) best )),
  (Spec n l r k best )
.

Definition solver_partial_solve_wit_1 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (q: Z) (cur: Z) (R_2: Z) (best: Z)  (PreH1 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH2 : (z = (k - 1 ))) (PreH3 : (q = (z ÷ cur ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000000000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100000000000)) (PreH8 : (1 <= l)) (PreH9 : (l <= n)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= x)) (PreH13 : (x <= n)) (PreH14 : (n <= cur)) (PreH15 : (cur <= R_2)) (PreH16 : (R_2 <= (2 * n ))) (PreH17 : (0 <= q)) (PreH18 : (q <= (k - 1 ))) (PreH19 : (QuotientBlock k cur R_2 q )) (PreH20 : ((-1) <= best)) (PreH21 : (best <= n)) (PreH22 : (CandySearchBlock n x k cur R_2 0 best )),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= cur) ”
  &&  “ (cur <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k cur R_2 q ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (CandySearchBlock n x k cur R_2 0 best ) ”
  &&  “ (x = ((((r - l ) + n ) % ( n ) ) + 1 )) ”
  &&  “ (z = (k - 1 )) ”
  &&  “ (q = (z ÷ cur )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= n) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (n <= cur) ”
  &&  “ (cur <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k cur R_2 q ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= n) ”
  &&  “ (CandySearchBlock n x k cur R_2 0 best ) ”
  &&  emp
.

Definition solver_partial_solve_wit_2 :=
forall (n: Z) (l: Z) (r: Z) (k: Z) (x: Z) (z: Z) (q: Z) (cur: Z) (R_2: Z) (best: Z) (new_best: Z)  (PreH1 : ((-1) <= new_best)) (PreH2 : (new_best <= n)) (PreH3 : (CandySearchBlock n x k cur R_2 (0 + 1 ) new_best )) (PreH4 : (x = ((((r - l ) + n ) % ( n ) ) + 1 ))) (PreH5 : (z = (k - 1 ))) (PreH6 : (q = (z ÷ cur ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 100000000000)) (PreH11 : (1 <= l)) (PreH12 : (l <= n)) (PreH13 : (1 <= r)) (PreH14 : (r <= n)) (PreH15 : (1 <= x)) (PreH16 : (x <= n)) (PreH17 : (n <= cur)) (PreH18 : (cur <= R_2)) (PreH19 : (R_2 <= (2 * n ))) (PreH20 : (0 <= q)) (PreH21 : (q <= (k - 1 ))) (PreH22 : (QuotientBlock k cur R_2 q )) (PreH23 : ((-1) <= best)) (PreH24 : (best <= n)) (PreH25 : (CandySearchBlock n x k cur R_2 0 best )),
  TT && emp 
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (n <= cur) ”
  &&  “ (cur <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k cur R_2 q ) ”
  &&  “ ((-1) <= new_best) ”
  &&  “ (new_best <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (CandySearchBlock n x k cur R_2 1 new_best ) ”
  &&  “ ((-1) <= new_best) ”
  &&  “ (new_best <= n) ”
  &&  “ (CandySearchBlock n x k cur R_2 (0 + 1 ) new_best ) ”
  &&  “ (x = ((((r - l ) + n ) % ( n ) ) + 1 )) ”
  &&  “ (z = (k - 1 )) ”
  &&  “ (q = (z ÷ cur )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000000000) ”
  &&  “ (1 <= l) ”
  &&  “ (l <= n) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (n <= cur) ”
  &&  “ (cur <= R_2) ”
  &&  “ (R_2 <= (2 * n )) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= (k - 1 )) ”
  &&  “ (QuotientBlock k cur R_2 q ) ”
  &&  “ ((-1) <= best) ”
  &&  “ (best <= n) ”
  &&  “ (CandySearchBlock n x k cur R_2 0 best ) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_maxll_return_wit_1 : maxll_return_wit_1.
Axiom proof_of_maxll_return_wit_2 : maxll_return_wit_2.
Axiom proof_of_minll_return_wit_1 : minll_return_wit_1.
Axiom proof_of_minll_return_wit_2 : minll_return_wit_2.
Axiom proof_of_ceildiv_safety_wit_1 : ceildiv_safety_wit_1.
Axiom proof_of_ceildiv_safety_wit_2 : ceildiv_safety_wit_2.
Axiom proof_of_ceildiv_safety_wit_3 : ceildiv_safety_wit_3.
Axiom proof_of_ceildiv_safety_wit_4 : ceildiv_safety_wit_4.
Axiom proof_of_ceildiv_safety_wit_5 : ceildiv_safety_wit_5.
Axiom proof_of_ceildiv_safety_wit_6 : ceildiv_safety_wit_6.
Axiom proof_of_ceildiv_return_wit_1 : ceildiv_return_wit_1.
Axiom proof_of_ceildiv_return_wit_2 : ceildiv_return_wit_2.
Axiom proof_of_check_safety_wit_1 : check_safety_wit_1.
Axiom proof_of_check_safety_wit_2 : check_safety_wit_2.
Axiom proof_of_check_safety_wit_3 : check_safety_wit_3.
Axiom proof_of_check_safety_wit_4 : check_safety_wit_4.
Axiom proof_of_check_safety_wit_5 : check_safety_wit_5.
Axiom proof_of_check_safety_wit_6 : check_safety_wit_6.
Axiom proof_of_check_safety_wit_7 : check_safety_wit_7.
Axiom proof_of_check_safety_wit_8 : check_safety_wit_8.
Axiom proof_of_check_safety_wit_9 : check_safety_wit_9.
Axiom proof_of_check_safety_wit_10 : check_safety_wit_10.
Axiom proof_of_check_safety_wit_11 : check_safety_wit_11.
Axiom proof_of_check_safety_wit_12 : check_safety_wit_12.
Axiom proof_of_check_safety_wit_13 : check_safety_wit_13.
Axiom proof_of_check_safety_wit_14 : check_safety_wit_14.
Axiom proof_of_check_safety_wit_15 : check_safety_wit_15.
Axiom proof_of_check_safety_wit_16 : check_safety_wit_16.
Axiom proof_of_check_safety_wit_17 : check_safety_wit_17.
Axiom proof_of_check_safety_wit_18 : check_safety_wit_18.
Axiom proof_of_check_safety_wit_19 : check_safety_wit_19.
Axiom proof_of_check_safety_wit_20 : check_safety_wit_20.
Axiom proof_of_check_safety_wit_21 : check_safety_wit_21.
Axiom proof_of_check_safety_wit_22 : check_safety_wit_22.
Axiom proof_of_check_safety_wit_23 : check_safety_wit_23.
Axiom proof_of_check_safety_wit_24 : check_safety_wit_24.
Axiom proof_of_check_safety_wit_25 : check_safety_wit_25.
Axiom proof_of_check_safety_wit_26 : check_safety_wit_26.
Axiom proof_of_check_safety_wit_27 : check_safety_wit_27.
Axiom proof_of_check_safety_wit_28 : check_safety_wit_28.
Axiom proof_of_check_safety_wit_29 : check_safety_wit_29.
Axiom proof_of_check_safety_wit_30 : check_safety_wit_30.
Axiom proof_of_check_safety_wit_31 : check_safety_wit_31.
Axiom proof_of_check_safety_wit_32 : check_safety_wit_32.
Axiom proof_of_check_safety_wit_33 : check_safety_wit_33.
Axiom proof_of_check_safety_wit_34 : check_safety_wit_34.
Axiom proof_of_check_safety_wit_35 : check_safety_wit_35.
Axiom proof_of_check_safety_wit_36 : check_safety_wit_36.
Axiom proof_of_check_safety_wit_37 : check_safety_wit_37.
Axiom proof_of_check_safety_wit_38 : check_safety_wit_38.
Axiom proof_of_check_safety_wit_39 : check_safety_wit_39.
Axiom proof_of_check_safety_wit_40 : check_safety_wit_40.
Axiom proof_of_check_safety_wit_41 : check_safety_wit_41.
Axiom proof_of_check_safety_wit_42 : check_safety_wit_42.
Axiom proof_of_check_safety_wit_43 : check_safety_wit_43.
Axiom proof_of_check_safety_wit_44 : check_safety_wit_44.
Axiom proof_of_check_safety_wit_45 : check_safety_wit_45.
Axiom proof_of_check_safety_wit_46 : check_safety_wit_46.
Axiom proof_of_check_safety_wit_47 : check_safety_wit_47.
Axiom proof_of_check_safety_wit_48 : check_safety_wit_48.
Axiom proof_of_check_safety_wit_49 : check_safety_wit_49.
Axiom proof_of_check_safety_wit_50 : check_safety_wit_50.
Axiom proof_of_check_safety_wit_51 : check_safety_wit_51.
Axiom proof_of_check_safety_wit_52 : check_safety_wit_52.
Axiom proof_of_check_safety_wit_53 : check_safety_wit_53.
Axiom proof_of_check_safety_wit_54 : check_safety_wit_54.
Axiom proof_of_check_entail_wit_1_1 : check_entail_wit_1_1.
Axiom proof_of_check_entail_wit_1_2 : check_entail_wit_1_2.
Axiom proof_of_check_entail_wit_1_3 : check_entail_wit_1_3.
Axiom proof_of_check_entail_wit_1_4 : check_entail_wit_1_4.
Axiom proof_of_check_return_wit_1 : check_return_wit_1.
Axiom proof_of_check_return_wit_2 : check_return_wit_2.
Axiom proof_of_check_return_wit_3 : check_return_wit_3.
Axiom proof_of_check_return_wit_4 : check_return_wit_4.
Axiom proof_of_check_return_wit_5 : check_return_wit_5.
Axiom proof_of_check_return_wit_6 : check_return_wit_6.
Axiom proof_of_check_return_wit_7 : check_return_wit_7.
Axiom proof_of_check_partial_solve_wit_1_pure : check_partial_solve_wit_1_pure.
Axiom proof_of_check_partial_solve_wit_1 : check_partial_solve_wit_1.
Axiom proof_of_check_partial_solve_wit_2_pure : check_partial_solve_wit_2_pure.
Axiom proof_of_check_partial_solve_wit_2 : check_partial_solve_wit_2.
Axiom proof_of_check_partial_solve_wit_3 : check_partial_solve_wit_3.
Axiom proof_of_check_partial_solve_wit_4 : check_partial_solve_wit_4.
Axiom proof_of_check_partial_solve_wit_5 : check_partial_solve_wit_5.
Axiom proof_of_check_partial_solve_wit_6 : check_partial_solve_wit_6.
Axiom proof_of_check_partial_solve_wit_7 : check_partial_solve_wit_7.
Axiom proof_of_check_partial_solve_wit_8_pure : check_partial_solve_wit_8_pure.
Axiom proof_of_check_partial_solve_wit_8 : check_partial_solve_wit_8.
Axiom proof_of_check_partial_solve_wit_9 : check_partial_solve_wit_9.
Axiom proof_of_check_partial_solve_wit_10_pure : check_partial_solve_wit_10_pure.
Axiom proof_of_check_partial_solve_wit_10 : check_partial_solve_wit_10.
Axiom proof_of_check_partial_solve_wit_11 : check_partial_solve_wit_11.
Axiom proof_of_check_partial_solve_wit_12 : check_partial_solve_wit_12.
Axiom proof_of_check_partial_solve_wit_13 : check_partial_solve_wit_13.
Axiom proof_of_check_partial_solve_wit_14 : check_partial_solve_wit_14.
Axiom proof_of_check_partial_solve_wit_15_pure : check_partial_solve_wit_15_pure.
Axiom proof_of_check_partial_solve_wit_15 : check_partial_solve_wit_15.
Axiom proof_of_check_partial_solve_wit_16_pure : check_partial_solve_wit_16_pure.
Axiom proof_of_check_partial_solve_wit_16 : check_partial_solve_wit_16.
Axiom proof_of_check_partial_solve_wit_17_pure : check_partial_solve_wit_17_pure.
Axiom proof_of_check_partial_solve_wit_17 : check_partial_solve_wit_17.
Axiom proof_of_check_partial_solve_wit_18_pure : check_partial_solve_wit_18_pure.
Axiom proof_of_check_partial_solve_wit_18 : check_partial_solve_wit_18.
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
Axiom proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Axiom proof_of_solver_safety_wit_26 : solver_safety_wit_26.
Axiom proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Axiom proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Axiom proof_of_solver_safety_wit_29 : solver_safety_wit_29.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.

End VC_Correct.
