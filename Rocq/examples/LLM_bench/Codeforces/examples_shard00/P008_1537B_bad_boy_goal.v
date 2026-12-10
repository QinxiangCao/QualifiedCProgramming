From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64;  * i64], void)%ctype :=
  fun F =>
ALL (start: (Z * Z)),
HoareFun ([i64; i64; i64; i64;  * i64], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as i), ((_ as j), (_ as out))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (i = (zpair_fst (start))) ”
  &&  “ (j = (zpair_snd (start))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= m) ”
  &&  (Int64Array.undef_full out 4 )))
  (fun '((_ as n), ((_ as m), ((_ as i), ((_ as j), (_ as out))))) (_ : unit) =>
  (EX (p: (Z * Z))  (q: (Z * Z)) ,
  “ (Spec n m start p q ) ”
  &&  (Int64Array.full out 4 ((@cons Z) ((zpair_fst (p))) (((@cons Z) ((zpair_snd (p))) (((@cons Z) ((zpair_fst (q))) (((@cons Z) ((zpair_snd (q))) ((@nil Z))))))))) )))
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
forall (start: (Z * Z)) (n: Z) (m: Z) (i: Z) (j: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int64  |-> i)
  **  ((( &( "j" ) )) # Int64  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.undef_full out 4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (start: (Z * Z)) (n: Z) (m: Z) (i: Z) (j: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)),
  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int64  |-> i)
  **  ((( &( "j" ) )) # Int64  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (Int64Array.undef_full out 4 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (start: (Z * Z)) (n: Z) (m: Z) (i: Z) (j: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)),
  (((out + (0 * sizeof(INT64)))) # Int64  |-> 1)
  **  (Int64Array.undef_seg out 1 4 )
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int64  |-> i)
  **  ((( &( "j" ) )) # Int64  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (start: (Z * Z)) (n: Z) (m: Z) (i: Z) (j: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)),
  (((out + (0 * sizeof(INT64)))) # Int64  |-> 1)
  **  (Int64Array.undef_seg out 1 4 )
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int64  |-> i)
  **  ((( &( "j" ) )) # Int64  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (start: (Z * Z)) (n: Z) (m: Z) (i: Z) (j: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)),
  (((out + (1 * sizeof(INT64)))) # Int64  |-> 1)
  **  (Int64Array.undef_seg out (1 + 1 ) 4 )
  **  (((out + (0 * sizeof(INT64)))) # Int64  |-> 1)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int64  |-> i)
  **  ((( &( "j" ) )) # Int64  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_6 :=
forall (start: (Z * Z)) (n: Z) (m: Z) (i: Z) (j: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)),
  (Int64Array.undef_seg out ((1 + 1 ) + 1 ) 4 )
  **  (((out + (2 * sizeof(INT64)))) # Int64  |-> n)
  **  (((out + (1 * sizeof(INT64)))) # Int64  |-> 1)
  **  (((out + (0 * sizeof(INT64)))) # Int64  |-> 1)
  **  ((( &( "n" ) )) # Int64  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int64  |-> i)
  **  ((( &( "j" ) )) # Int64  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_return_wit_1 :=
(
forall (start: (Z * Z)) (n: Z) (m: Z) (i: Z) (j: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)),
  (Int64Array.undef_seg out (((1 + 1 ) + 1 ) + 1 ) 4 )
  **  (((out + (3 * sizeof(INT64)))) # Int64  |-> m)
  **  (((out + (2 * sizeof(INT64)))) # Int64  |-> n)
  **  (((out + (1 * sizeof(INT64)))) # Int64  |-> 1)
  **  (((out + (0 * sizeof(INT64)))) # Int64  |-> 1)
|--
  EX (p: (Z * Z))  (q: (Z * Z)) ,
  “ (Spec n m start p q ) ”
  &&  (Int64Array.full out 4 ((@cons Z) ((zpair_fst (p))) (((@cons Z) ((zpair_snd (p))) (((@cons Z) ((zpair_fst (q))) (((@cons Z) ((zpair_snd (q))) ((@nil Z))))))))) )
) \/
(
forall (start: (Z * Z)) (n: Z) (m: Z) (i: Z) (j: Z) (out: Z)  (PreH1 : (1 <= INT64_MAX)) (PreH2 : (n <= INT64_MAX)) (PreH3 : (m <= INT64_MAX)) (PreH4 : (1 >= INT64_MIN)) (PreH5 : (n >= INT64_MIN)) (PreH6 : (m >= INT64_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000000)) (PreH11 : (i = (zpair_fst (start)))) (PreH12 : (j = (zpair_snd (start)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= j)) (PreH16 : (j <= m)),
  (((out + (3 * sizeof(INT64)))) # Int64  |-> m)
  **  (((out + (2 * sizeof(INT64)))) # Int64  |-> n)
  **  (((out + (1 * sizeof(INT64)))) # Int64  |-> 1)
  **  (((out + (0 * sizeof(INT64)))) # Int64  |-> 1)
|--
  EX (p: (Z * Z))  (q: (Z * Z)) ,
  “ (Spec n m start p q ) ”
  &&  (Int64Array.full out 4 ((@cons Z) ((zpair_fst (p))) (((@cons Z) ((zpair_snd (p))) (((@cons Z) ((zpair_fst (q))) (((@cons Z) ((zpair_snd (q))) ((@nil Z))))))))) )
).

Definition solver_partial_solve_wit_1 :=
forall (start: (Z * Z)) (n: Z) (m: Z) (i: Z) (j: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)),
  (Int64Array.undef_full out 4 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (i = (zpair_fst (start))) ”
  &&  “ (j = (zpair_snd (start))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= m) ”
  &&  (((out + (0 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg out 1 4 )
.

Definition solver_partial_solve_wit_2 :=
forall (start: (Z * Z)) (n: Z) (m: Z) (i: Z) (j: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)),
  (((out + (0 * sizeof(INT64)))) # Int64  |-> 1)
  **  (Int64Array.undef_seg out 1 4 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (i = (zpair_fst (start))) ”
  &&  “ (j = (zpair_snd (start))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= m) ”
  &&  (((out + (1 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg out (1 + 1 ) 4 )
  **  (((out + (0 * sizeof(INT64)))) # Int64  |-> 1)
.

Definition solver_partial_solve_wit_3 :=
forall (start: (Z * Z)) (n: Z) (m: Z) (i: Z) (j: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)),
  (((out + (1 * sizeof(INT64)))) # Int64  |-> 1)
  **  (Int64Array.undef_seg out (1 + 1 ) 4 )
  **  (((out + (0 * sizeof(INT64)))) # Int64  |-> 1)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (i = (zpair_fst (start))) ”
  &&  “ (j = (zpair_snd (start))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= m) ”
  &&  (((out + (2 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_missing_i out 2 (1 + 1 ) 4 )
  **  (((out + (1 * sizeof(INT64)))) # Int64  |-> 1)
  **  (((out + (0 * sizeof(INT64)))) # Int64  |-> 1)
.

Definition solver_partial_solve_wit_4 :=
forall (start: (Z * Z)) (n: Z) (m: Z) (i: Z) (j: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)),
  (Int64Array.undef_seg out ((1 + 1 ) + 1 ) 4 )
  **  (((out + (2 * sizeof(INT64)))) # Int64  |-> n)
  **  (((out + (1 * sizeof(INT64)))) # Int64  |-> 1)
  **  (((out + (0 * sizeof(INT64)))) # Int64  |-> 1)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (i = (zpair_fst (start))) ”
  &&  “ (j = (zpair_snd (start))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= m) ”
  &&  (((out + (3 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_missing_i out 3 ((1 + 1 ) + 1 ) 4 )
  **  (((out + (2 * sizeof(INT64)))) # Int64  |-> n)
  **  (((out + (1 * sizeof(INT64)))) # Int64  |-> 1)
  **  (((out + (0 * sizeof(INT64)))) # Int64  |-> 1)
.

Module Type VC_Correct.


Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.

End VC_Correct.
