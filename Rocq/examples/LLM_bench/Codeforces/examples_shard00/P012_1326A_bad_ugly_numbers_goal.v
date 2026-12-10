From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P012_1326A_bad_ugly_numbers_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32;  * i8], i32)%ctype :=
  fun F =>
HoareFun ([i32;  * i8], i32)%ctype
  (fun '((_ as n), (_ as out)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (CharArray.undef_full out 100001 )))
  (fun '((_ as n), (_ as out)) retval =>
(orp
  (“ (retval = (-1)) ”
  &&  “ (Spec n (@None (@list Z)) ) ”
  &&  (CharArray.undef_full out 100001 ))
  (EX (digits: (@list Z))  (chars: (@list Z)) ,
  “ (Spec n ((@Some (@list Z)) (digits)) ) ”
  &&  “ (((@Zlength Z) (chars)) = ((@Zlength Z) (digits))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (digits)))) -> ((Znth i chars 0) = ((Znth i digits 0) + 48 ))) ”
  &&  “ (retval = ((@Zlength Z) (digits))) ”
  &&  (CharArray.full out (((@Zlength Z) (chars)) + 1 ) ((@app Z) (chars) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (chars)) + 1 ) 100001 ))))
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
forall (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 100001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (out: Z)  (PreH1 : (n = 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 100001 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (out: Z)  (PreH1 : (n = 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 100001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (out: Z)  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 100001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (out: Z)  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 100001 )
|--
  “ (50 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 50) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (out: Z)  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  ((( &( "i" ) )) # Int  |->_)
  **  (((out + (0 * sizeof(CHAR)))) # Char  |-> 50)
  **  (CharArray.undef_seg out 1 100001 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (out: Z) (chars: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (chars)) = i)) (PreH7 : ((Znth 0 chars 0) = 50)) (PreH8 : forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51))),
  (CharArray.seg out 0 (i + 1 ) ((@app Z) (chars) (((@cons Z) (51) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) 100001 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (out: Z) (chars: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (chars)) = i)) (PreH7 : ((Znth 0 chars 0) = 50)) (PreH8 : forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51))),
  (CharArray.seg out 0 (i + 1 ) ((@app Z) (chars) (((@cons Z) (51) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) 100001 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (out: Z) (chars: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (chars)) = i)) (PreH7 : ((Znth 0 chars 0) = 50)) (PreH8 : forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.seg out 0 i chars )
  **  (CharArray.undef_seg out i 100001 )
|--
  “ (51 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 51) ”
.

Definition solver_safety_wit_10 :=
forall (n: Z) (out: Z) (chars: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (chars)) = i)) (PreH7 : ((Znth 0 chars 0) = 50)) (PreH8 : forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 i chars )
  **  (CharArray.undef_seg out i 100001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z) (out: Z)  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  (((out + (0 * sizeof(CHAR)))) # Char  |-> 50)
  **  (CharArray.undef_seg out 1 100001 )
|--
  EX (chars: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (chars)) = 1) ”
  &&  “ ((Znth 0 chars 0) = 50) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k < 1)) -> ((Znth k chars 0) = 51)) ”
  &&  (CharArray.seg out 0 1 chars )
  **  (CharArray.undef_seg out 1 100001 )
) \/
(
forall (n: Z) (out: Z)  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  (((out + (0 * sizeof(CHAR)))) # Char  |-> 50)
|--
  EX (chars: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (chars)) = 1) ”
  &&  “ ((Znth 0 chars 0) = 50) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k < 1)) -> ((Znth k chars 0) = 51)) ”
  &&  (CharArray.seg out 0 1 chars )
).

Definition solver_entail_wit_2 :=
(
forall (n: Z) (out: Z) (chars: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (chars)) = i)) (PreH7 : ((Znth 0 chars 0) = 50)) (PreH8 : forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51))),
  (CharArray.seg out 0 (i + 1 ) ((@app Z) (chars) (((@cons Z) (51) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) 100001 )
|--
  EX (chars_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (chars_2)) = (i + 1 )) ”
  &&  “ ((Znth 0 chars_2 0) = 50) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k < (i + 1 ))) -> ((Znth k chars_2 0) = 51)) ”
  &&  (CharArray.seg out 0 (i + 1 ) chars_2 )
  **  (CharArray.undef_seg out (i + 1 ) 100001 )
) \/
(
forall (n: Z) (chars: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (chars)) = i)) (PreH7 : ((Znth 0 chars 0) = 50)) (PreH8 : forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51))),
  TT && emp 
|--
  “ forall (k : Z), (((1 <= k) /\ (k < (i + 1 ))) -> ((Znth k ((@app Z) (chars) (((@cons Z) (51) ((@nil Z))))) 0) = 51)) ”
  &&  “ ((Znth 0 ((@app Z) (chars) (((@cons Z) (51) ((@nil Z))))) 0) = 50) ”
  &&  “ (((@Zlength Z) (((@app Z) (chars) (((@cons Z) (51) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (n: Z) (chars: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (chars)) = i)) (PreH7 : ((Znth 0 chars 0) = 50)) (PreH8 : forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51))),
  forall (k : Z), (((1 <= k) /\ (k < (i + 1 ))) -> ((Znth k ((@app Z) (chars) (((@cons Z) (51) ((@nil Z))))) 0) = 51))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (n: Z) (chars: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (chars)) = i)) (PreH7 : ((Znth 0 chars 0) = 50)) (PreH8 : forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51))),
  ((Znth 0 ((@app Z) (chars) (((@cons Z) (51) ((@nil Z))))) 0) = 50)
.

Definition solver_entail_wit_2_split_goal_3 :=
forall (n: Z) (chars: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (chars)) = i)) (PreH7 : ((Znth 0 chars 0) = 50)) (PreH8 : forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51))),
  (((@Zlength Z) (((@app Z) (chars) (((@cons Z) (51) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_return_wit_1 :=
(
forall (n: Z) (out: Z) (chars: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (chars)) = i)) (PreH7 : ((Znth 0 chars 0) = 50)) (PreH8 : forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51))),
  (CharArray.seg out 0 (i + 1 ) ((@app Z) (chars) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) 100001 )
|--
  EX (digits: (@list Z))  (chars_2: (@list Z)) ,
  “ (Spec n ((@Some (@list Z)) (digits)) ) ”
  &&  “ (((@Zlength Z) (chars_2)) = ((@Zlength Z) (digits))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < ((@Zlength Z) (digits)))) -> ((Znth i_2 chars_2 0) = ((Znth i_2 digits 0) + 48 ))) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  (CharArray.full out (((@Zlength Z) (chars_2)) + 1 ) ((@app Z) (chars_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (chars_2)) + 1 ) 100001 )
) \/
(
forall (n: Z) (out: Z) (chars: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (chars)) = i)) (PreH7 : ((Znth 0 chars 0) = 50)) (PreH8 : forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51))),
  (CharArray.seg out 0 (i + 1 ) ((@app Z) (chars) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) 100001 )
|--
  EX (digits: (@list Z))  (chars_2: (@list Z)) ,
  “ (Spec n ((@Some (@list Z)) (digits)) ) ”
  &&  “ (((@Zlength Z) (chars_2)) = ((@Zlength Z) (digits))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < ((@Zlength Z) (digits)))) -> ((Znth i_2 chars_2 0) = ((Znth i_2 digits 0) + 48 ))) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  (CharArray.full out (((@Zlength Z) (chars_2)) + 1 ) ((@app Z) (chars_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (chars_2)) + 1 ) 100001 )
).

Definition solver_return_wit_2 :=
forall (n: Z) (out: Z)  (PreH1 : (n = 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  (CharArray.undef_full out 100001 )
|--
  (“ ((-1) = (-1)) ”
  &&  “ (Spec n (@None (@list Z)) ) ”
  &&  (CharArray.undef_full out 100001 ))
  ||
  (EX (digits: (@list Z))  (chars: (@list Z)) ,
  “ (Spec n ((@Some (@list Z)) (digits)) ) ”
  &&  “ (((@Zlength Z) (chars)) = ((@Zlength Z) (digits))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (digits)))) -> ((Znth i chars 0) = ((Znth i digits 0) + 48 ))) ”
  &&  “ ((-1) = ((@Zlength Z) (digits))) ”
  &&  (CharArray.full out (((@Zlength Z) (chars)) + 1 ) ((@app Z) (chars) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (chars)) + 1 ) 100001 ))
.

Definition solver_partial_solve_wit_1 :=
forall (n: Z) (out: Z)  (PreH1 : (n <> 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)),
  (CharArray.undef_full out 100001 )
|--
  “ (n <> 1) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  (((out + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out 1 100001 )
.

Definition solver_partial_solve_wit_2 :=
forall (n: Z) (out: Z) (chars: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (chars)) = i)) (PreH7 : ((Znth 0 chars 0) = 50)) (PreH8 : forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51))),
  (CharArray.seg out 0 i chars )
  **  (CharArray.undef_seg out i 100001 )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (chars)) = i) ”
  &&  “ ((Znth 0 chars 0) = 50) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51)) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (i + 1 ) 100001 )
  **  (CharArray.seg out 0 i chars )
.

Definition solver_partial_solve_wit_3 :=
forall (n: Z) (out: Z) (chars: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (chars)) = i)) (PreH7 : ((Znth 0 chars 0) = 50)) (PreH8 : forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51))),
  (CharArray.seg out 0 i chars )
  **  (CharArray.undef_seg out i 100001 )
|--
  “ (i >= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (chars)) = i) ”
  &&  “ ((Znth 0 chars 0) = 50) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k < i)) -> ((Znth k chars 0) = 51)) ”
  &&  (((out + (n * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out n i 100001 )
  **  (CharArray.seg out 0 i chars )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.

End VC_Correct.
