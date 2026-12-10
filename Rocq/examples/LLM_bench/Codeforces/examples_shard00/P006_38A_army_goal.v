From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P006_38A_army_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (years: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as d), ((_ as a), (_ as b))) =>
  (“ (2 <= (((@Zlength Z) (years)) + 1 )) ”
  &&  “ ((((@Zlength Z) (years)) + 1 ) <= 100) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100))) ”
  &&  “ (1 <= a) ”
  &&  “ (a < b) ”
  &&  “ (b <= (((@Zlength Z) (years)) + 1 )) ”
  &&  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )))
  (fun '((_ as d), ((_ as a), (_ as b))) retval =>
  (“ (Spec (((@Zlength Z) (years)) + 1 ) years a b retval ) ”
  &&  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )))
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
forall (years: (@list Z)) (d: Z) (a: Z) (b: Z)  (PreH1 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH2 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH3 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH4 : (1 <= a)) (PreH5 : (a < b)) (PreH6 : (b <= (((@Zlength Z) (years)) + 1 ))),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (years: (@list Z)) (d: Z) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> (ans + (Znth i ((@cons Z) (0) (years)) 0) ))
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_3 :=
forall (years: (@list Z)) (d: Z) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> (ans + (Znth i ((@cons Z) (0) (years)) 0) ))
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
(
forall (years: (@list Z)) (d: Z) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
|--
  “ ((ans + (Znth i ((@cons Z) (0) (years)) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ans + (Znth i ((@cons Z) (0) (years)) 0) )) ”
) \/
(
forall (years: (@list Z)) (d: Z) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
|--
  “ ((ans + (Znth i ((@cons Z) (0) (years)) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ans + (Znth i ((@cons Z) (0) (years)) 0) )) ”
).

Definition solver_safety_wit_4_split_goal_1 :=
forall (years: (@list Z)) (d: Z) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
|--
  “ ((ans + (Znth i ((@cons Z) (0) (years)) 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_4_split_goal_2 :=
forall (years: (@list Z)) (d: Z) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
|--
  “ ((INT_MIN) <= (ans + (Znth i ((@cons Z) (0) (years)) 0) )) ”
.

Definition solver_entail_wit_1 :=
(
forall (years: (@list Z)) (d: Z) (a: Z) (b: Z)  (PreH1 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH2 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH3 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH4 : (1 <= a)) (PreH5 : (a < b)) (PreH6 : (b <= (((@Zlength Z) (years)) + 1 ))),
  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
|--
  “ (2 <= (((@Zlength Z) (years)) + 1 )) ”
  &&  “ ((((@Zlength Z) (years)) + 1 ) <= 100) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100))) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= a) ”
  &&  “ (a <= b) ”
  &&  “ (b <= (((@Zlength Z) (years)) + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (100 * (a - a ) )) ”
  &&  “ (Spec (((@Zlength Z) (years)) + 1 ) years a a 0 ) ”
  &&  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
) \/
(
forall (years: (@list Z)) (a: Z) (b: Z)  (PreH1 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH2 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH3 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH4 : (1 <= a)) (PreH5 : (a < b)) (PreH6 : (b <= (((@Zlength Z) (years)) + 1 ))),
  TT && emp 
|--
  “ (Spec (((@Zlength Z) (years)) + 1 ) years a a 0 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (years: (@list Z)) (a: Z) (b: Z)  (PreH1 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH2 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH3 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH4 : (1 <= a)) (PreH5 : (a < b)) (PreH6 : (b <= (((@Zlength Z) (years)) + 1 ))),
  (Spec (((@Zlength Z) (years)) + 1 ) years a a 0 )
.

Definition solver_entail_wit_2 :=
(
forall (years: (@list Z)) (d: Z) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
|--
  “ (2 <= (((@Zlength Z) (years)) + 1 )) ”
  &&  “ ((((@Zlength Z) (years)) + 1 ) <= 100) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100))) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= b) ”
  &&  “ (b <= (((@Zlength Z) (years)) + 1 )) ”
  &&  “ (0 <= (ans + (Znth i ((@cons Z) (0) (years)) 0) )) ”
  &&  “ ((ans + (Znth i ((@cons Z) (0) (years)) 0) ) <= (100 * ((i + 1 ) - a ) )) ”
  &&  “ (Spec (((@Zlength Z) (years)) + 1 ) years a (i + 1 ) (ans + (Znth i ((@cons Z) (0) (years)) 0) ) ) ”
  &&  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
) \/
(
forall (years: (@list Z)) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  TT && emp 
|--
  “ (Spec (((@Zlength Z) (years)) + 1 ) years a (i + 1 ) (ans + (Znth i ((@cons Z) (0) (years)) 0) ) ) ”
  &&  “ ((ans + (Znth i ((@cons Z) (0) (years)) 0) ) <= (100 * ((i + 1 ) - a ) )) ”
  &&  “ (0 <= (ans + (Znth i ((@cons Z) (0) (years)) 0) )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (years: (@list Z)) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  (Spec (((@Zlength Z) (years)) + 1 ) years a (i + 1 ) (ans + (Znth i ((@cons Z) (0) (years)) 0) ) )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (years: (@list Z)) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  ((ans + (Znth i ((@cons Z) (0) (years)) 0) ) <= (100 * ((i + 1 ) - a ) ))
.

Definition solver_entail_wit_2_split_goal_3 :=
forall (years: (@list Z)) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  (0 <= (ans + (Znth i ((@cons Z) (0) (years)) 0) ))
.

Definition solver_return_wit_1 :=
(
forall (years: (@list Z)) (d: Z) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i >= b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
|--
  “ (Spec (((@Zlength Z) (years)) + 1 ) years a b ans ) ”
  &&  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
) \/
(
forall (years: (@list Z)) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i >= b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  TT && emp 
|--
  “ (Spec (((@Zlength Z) (years)) + 1 ) years a b ans ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (years: (@list Z)) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i >= b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  (Spec (((@Zlength Z) (years)) + 1 ) years a b ans )
.

Definition solver_partial_solve_wit_1 :=
forall (years: (@list Z)) (d: Z) (a: Z) (b: Z) (i: Z) (ans: Z)  (PreH1 : (i < b)) (PreH2 : (2 <= (((@Zlength Z) (years)) + 1 ))) (PreH3 : ((((@Zlength Z) (years)) + 1 ) <= 100)) (PreH4 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100)))) (PreH5 : (1 <= a)) (PreH6 : (a <= i)) (PreH7 : (i <= b)) (PreH8 : (b <= (((@Zlength Z) (years)) + 1 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= (100 * (i - a ) ))) (PreH11 : (Spec (((@Zlength Z) (years)) + 1 ) years a i ans )),
  (IntArray.full d (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
|--
  “ (i < b) ”
  &&  “ (2 <= (((@Zlength Z) (years)) + 1 )) ”
  &&  “ ((((@Zlength Z) (years)) + 1 ) <= 100) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (years)))) -> ((1 <= (Znth idx years 0)) /\ ((Znth idx years 0) <= 100))) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= i) ”
  &&  “ (i <= b) ”
  &&  “ (b <= (((@Zlength Z) (years)) + 1 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= (100 * (i - a ) )) ”
  &&  “ (Spec (((@Zlength Z) (years)) + 1 ) years a i ans ) ”
  &&  (((d + (i * sizeof(INT)))) # Int  |-> (Znth i ((@cons Z) (0) (years)) 0))
  **  (IntArray.missing_i d i 0 (((@Zlength Z) (years)) + 1 ) ((@cons Z) (0) (years)) )
  **  (IntArray.undef_seg d (((@Zlength Z) (years)) + 1 ) 101 )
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
