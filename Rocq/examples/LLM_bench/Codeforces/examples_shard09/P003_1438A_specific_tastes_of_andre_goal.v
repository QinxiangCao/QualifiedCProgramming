From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P003_1438A_specific_tastes_of_andre_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32;  * i32], void)%ctype :=
  fun F =>
HoareFun ([i32;  * i32], void)%ctype
  (fun '((_ as n), (_ as out)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  (IntArray.undef_full out n )))
  (fun '((_ as n), (_ as out)) (_ : unit) =>
  (EX (out_spec: (@list Z)) ,
  “ (Spec n out_spec ) ”
  &&  (IntArray.full out n out_spec )))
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
forall (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.undef_full out n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (out: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (written)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k written 0) = 1))),
  (IntArray.seg out 0 (i + 1 ) ((@app Z) (written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (out: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (written)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k written 0) = 1))),
  (IntArray.seg out 0 (i + 1 ) ((@app Z) (written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (out: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (written)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k written 0) = 1))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg out 0 i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)),
  (IntArray.undef_full out n )
|--
  EX (written: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (written)) = 0) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k written 0) = 1)) ”
  &&  (IntArray.seg out 0 0 written )
  **  (IntArray.undef_seg out 0 n )
) \/
(
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k (@nil Z) 0) = 1)) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k (@nil Z) 0) = 1))
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_2 :=
(
forall (n: Z) (out: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (written)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k written 0) = 1))),
  (IntArray.seg out 0 (i + 1 ) ((@app Z) (written) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg out (i + 1 ) n )
|--
  EX (written_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (written_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k written_2 0) = 1)) ”
  &&  (IntArray.seg out 0 (i + 1 ) written_2 )
  **  (IntArray.undef_seg out (i + 1 ) n )
) \/
(
forall (n: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (written)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k written 0) = 1))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k ((@app Z) (written) (((@cons Z) (1) ((@nil Z))))) 0) = 1)) ”
  &&  “ (((@Zlength Z) (((@app Z) (written) (((@cons Z) (1) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (n: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (written)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k written 0) = 1))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k ((@app Z) (written) (((@cons Z) (1) ((@nil Z))))) 0) = 1))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (n: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (written)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k written 0) = 1))),
  (((@Zlength Z) (((@app Z) (written) (((@cons Z) (1) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_return_wit_1 :=
(
forall (n: Z) (out: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (written)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k written 0) = 1))),
  (IntArray.seg out 0 i written )
  **  (IntArray.undef_seg out i n )
|--
  EX (out_spec: (@list Z)) ,
  “ (Spec n out_spec ) ”
  &&  (IntArray.full out n out_spec )
) \/
(
forall (n: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (written)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k written 0) = 1))),
  TT && emp 
|--
  “ (Spec n written ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (n: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (written)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k written 0) = 1))),
  (Spec n written )
.

Definition solver_partial_solve_wit_1 :=
forall (n: Z) (out: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (written)) = i)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k written 0) = 1))),
  (IntArray.seg out 0 i written )
  **  (IntArray.undef_seg out i n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (written)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k written 0) = 1)) ”
  &&  (((out + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out (i + 1 ) n )
  **  (IntArray.seg out 0 i written )
.

Module Type VC_Correct.


Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.

End VC_Correct.
